(* BSIM7_10953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44179488890711 ops=46277497 p=10 *)
Lemma bsim_10953_00 : halts (TM_from_str "1RB0LB_0LC1LE_1LG0LD_1LA1LF_1LC0RF_1RE1RF_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46277513). vm_cast_no_check (eq_refl (Some true)). Qed.
