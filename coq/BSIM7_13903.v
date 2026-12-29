(* BSIM7_13903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=18296141547 ops=22917462 p=10 *)
Lemma bsim_13903_00 : ~ halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1RE0LB_1LD1RE_1RG1LF_1LF0RA") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 22917478). vm_cast_no_check (eq_refl (Some false)). Qed.
