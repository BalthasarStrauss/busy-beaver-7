(* BSIM7_7914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60051686217014 ops=33878372 p=12 *)
Lemma bsim_7914_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RC1RD_0LB---_1RB0LG_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33878388). vm_cast_no_check (eq_refl (Some true)). Qed.
