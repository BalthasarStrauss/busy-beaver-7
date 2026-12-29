(* BSIM7_3861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41220153064 ops=34849677 p=12 *)
Lemma bsim_3861_00 : halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB1RG_1LD1LE_0LC1RF_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34849693). vm_cast_no_check (eq_refl (Some true)). Qed.
