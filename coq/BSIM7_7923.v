(* BSIM7_7923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656202642093 ops=34103007 p=7 *)
Lemma bsim_7923_00 : halts (TM_from_str "1RB1RB_0RC1LD_0LD0LB_1LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
