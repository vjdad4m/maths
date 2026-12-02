import RupData

namespace PlanarObstructionData
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem checked16 : ∀ i : Fin 64,
    RupLite.checks certificate (16*64+i.val)=true := by decide +kernel

theorem checked17 : ∀ i : Fin 64,
    RupLite.checks certificate (17*64+i.val)=true := by decide +kernel

theorem checked18 : ∀ i : Fin 64,
    RupLite.checks certificate (18*64+i.val)=true := by decide +kernel

theorem checked19 : ∀ i : Fin 64,
    RupLite.checks certificate (19*64+i.val)=true := by decide +kernel


#print axioms checked16
#print axioms checked17
#print axioms checked18
#print axioms checked19
end PlanarObstructionData
