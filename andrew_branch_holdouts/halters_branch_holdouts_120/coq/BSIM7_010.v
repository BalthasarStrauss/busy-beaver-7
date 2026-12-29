(* BSIM7_010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302634602435 ops=43472277 p=12 *)
Lemma bsim_010_00 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LA_1LE1RB_0LA0LE_0RG---_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472293). vm_cast_no_check (eq_refl (Some true)). Qed.
