(* BSIM7_8351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25059002449118 ops=39190859 p=12 *)
Lemma bsim_8351_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LF_1RE0RD_1LE0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39190875). vm_cast_no_check (eq_refl (Some true)). Qed.
