(* BSIM7_4972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55426274067269 ops=20310921 p=12 *)
Lemma bsim_4972_00 : halts (TM_from_str "1RB0LC_1LA0RD_0RD1LB_1LE1RC_1LF---_1RA0LG_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20310937). vm_cast_no_check (eq_refl (Some true)). Qed.
