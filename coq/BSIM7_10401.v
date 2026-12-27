(* BSIM7_10401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=915893751148814 ops=44389832 p=12 *)
Lemma bsim_10401_00 : halts (TM_from_str "1RB1LA_1LC1RD_0LE1RB_1RC0RD_0LG1LF_0LB1LA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44389848). vm_cast_no_check (eq_refl (Some true)). Qed.
