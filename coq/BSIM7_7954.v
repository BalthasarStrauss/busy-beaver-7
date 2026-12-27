(* BSIM7_7954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=77513619333 ops=34658111 p=12 *)
Lemma bsim_7954_00 : ~ halts (TM_from_str "1RB1RA_1LC1RG_1RA1RD_0RE0RD_1LF0LF_1LE1LC_---0RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34658127). vm_cast_no_check (eq_refl (Some false)). Qed.
