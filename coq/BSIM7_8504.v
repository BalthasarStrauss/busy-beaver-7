(* BSIM7_8504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75539489296474 ops=40179137 p=10 *)
Lemma bsim_8504_00 : halts (TM_from_str "1RB---_0RC1RA_1RD1LD_1RE0RC_1LF1RA_0LG0LF_0RA1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40179153). vm_cast_no_check (eq_refl (Some true)). Qed.
