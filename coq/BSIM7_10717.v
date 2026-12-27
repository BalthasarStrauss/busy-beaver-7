(* BSIM7_10717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208496381877120 ops=44893472 p=12 *)
Lemma bsim_10717_00 : halts (TM_from_str "1RB0RD_1LC0LA_0LB1LD_1RE0LF_0RB0RE_1RC1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44893488). vm_cast_no_check (eq_refl (Some true)). Qed.
