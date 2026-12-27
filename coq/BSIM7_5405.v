(* BSIM7_5405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24321731121175 ops=27942645 p=10 *)
Lemma bsim_5405_00 : halts (TM_from_str "1RB1LE_0RC1LE_0RD1RC_1RE0RF_1LB0LA_1RG1LD_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27942661). vm_cast_no_check (eq_refl (Some true)). Qed.
