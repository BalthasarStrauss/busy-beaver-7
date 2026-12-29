(* BSIM7_4779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16383337246 ops=59323358 p=12 *)
Lemma bsim_4779_00 : halts (TM_from_str "1RB0LG_1RC1LB_1LD1RF_0RF1LE_0LA1LC_0RB1RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59323374). vm_cast_no_check (eq_refl (Some true)). Qed.
