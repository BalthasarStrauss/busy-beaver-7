(* BSIM7_13186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118816050779932 ops=29645662 p=10 *)
Lemma bsim_13186_00 : halts (TM_from_str "1RB0LA_0LC0LG_1LF1RD_0RE0RC_1LC0RD_0LA0LB_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29645678). vm_cast_no_check (eq_refl (Some true)). Qed.
