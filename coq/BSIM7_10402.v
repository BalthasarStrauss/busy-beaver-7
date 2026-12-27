(* BSIM7_10402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=969769872291808 ops=44389832 p=12 *)
Lemma bsim_10402_00 : halts (TM_from_str "1RB1LA_1LC1RD_0LE1RB_1RC0RD_0LG1LF_0LB1RA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44389848). vm_cast_no_check (eq_refl (Some true)). Qed.
