(* BSIM7_14853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20617149449613 ops=21567568 p=8 *)
Lemma bsim_14853_00 : halts (TM_from_str "1RB0LE_1RC1RB_1LD0RB_0LG1LA_0LB1LF_1LC0LA_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21567584). vm_cast_no_check (eq_refl (Some true)). Qed.
