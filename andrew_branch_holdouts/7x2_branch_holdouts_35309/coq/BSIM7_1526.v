(* BSIM7_1526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=971475577 ops=2767115 p=8 *)
Lemma bsim_1526_00 : ~ halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE1RC_1LB0LG_1LA0RC_1LE---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2767131). vm_cast_no_check (eq_refl (Some false)). Qed.
