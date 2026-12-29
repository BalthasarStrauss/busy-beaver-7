(* BSIM7_14318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88302803574103 ops=20936433 p=12 *)
Lemma bsim_14318_00 : halts (TM_from_str "1RB0LF_0LC0RC_1RA1LD_1RD1LE_1LA0RE_0LB1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20936449). vm_cast_no_check (eq_refl (Some true)). Qed.
