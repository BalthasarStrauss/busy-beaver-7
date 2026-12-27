(* BSIM7_8573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43926864097752 ops=27155392 p=10 *)
Lemma bsim_8573_00 : halts (TM_from_str "1RB1LD_1RC0LF_1RD1RA_1RE0RG_1LB0RC_0LB1RE_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27155408). vm_cast_no_check (eq_refl (Some true)). Qed.
