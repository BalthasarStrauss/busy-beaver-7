(* BSIM7_8887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22979877379000 ops=40957216 p=12 *)
Lemma bsim_8887_00 : halts (TM_from_str "1RB0RC_1RC0RD_1LD1RG_0LG0LE_1LD1LF_1LD---_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40957232). vm_cast_no_check (eq_refl (Some true)). Qed.
