(* BSIM7_11909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46419329826 ops=34241073 p=10 *)
Lemma bsim_11909_00 : halts (TM_from_str "1RB1RD_1LC0LF_1LG1RA_0RE1RE_1LB0RC_1LE0LF_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34241089). vm_cast_no_check (eq_refl (Some true)). Qed.
