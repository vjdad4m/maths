import RupData

namespace PlanarObstructionData
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem checked0 : ∀ i : Fin 64,
    RupLite.checks certificate (0*64+i.val)=true := by decide +kernel

theorem checked1 : ∀ i : Fin 64,
    RupLite.checks certificate (1*64+i.val)=true := by decide +kernel

theorem checked2 : ∀ i : Fin 64,
    RupLite.checks certificate (2*64+i.val)=true := by decide +kernel

theorem checked3 : ∀ i : Fin 64,
    RupLite.checks certificate (3*64+i.val)=true := by decide +kernel


#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
end PlanarObstructionData
