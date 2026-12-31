(* BSIM7_18227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17481980923129 ops=22258983 p=7 *)
Lemma bsim_18227_00 : halts (TM_from_str "1RB---_0LC1LG_1LE0RD_1LC1RF_1RD0LB_0RD1LC_0LF0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22258999). vm_cast_no_check (eq_refl (Some true)). Qed.
