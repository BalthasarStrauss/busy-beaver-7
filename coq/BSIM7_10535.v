(* BSIM7_10535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11800616811446 ops=20801425 p=12 *)
Lemma bsim_10535_00 : halts (TM_from_str "1RB1LD_1RC1LE_1RD0RC_1LA1RC_---1LF_1LG0LF_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20801441). vm_cast_no_check (eq_refl (Some true)). Qed.
