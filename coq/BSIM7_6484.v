(* BSIM7_6484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216842604279886 ops=20505244 p=12 *)
Lemma bsim_6484_00 : halts (TM_from_str "1RB1RD_1RC1RE_1LC0RD_0RA1LE_1LA0LF_0LG1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
