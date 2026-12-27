(* BSIM7_3463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=44565159361 ops=20045182 p=12 *)
Lemma bsim_3463_00 : ~ halts (TM_from_str "1RB0RC_1LC1RE_1RE1LD_1RB0LG_1RD1LF_0LE1RA_---0LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20045198). vm_cast_no_check (eq_refl (Some false)). Qed.
