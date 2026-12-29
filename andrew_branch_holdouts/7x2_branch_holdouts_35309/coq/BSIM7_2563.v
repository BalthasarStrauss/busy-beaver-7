(* BSIM7_2563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12141412724216 ops=17523112 p=12 *)
Lemma bsim_2563_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0LD1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17523128). vm_cast_no_check (eq_refl (Some true)). Qed.
