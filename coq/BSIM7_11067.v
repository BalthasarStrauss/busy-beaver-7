(* BSIM7_11067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124041112208 ops=27689190 p=12 *)
Lemma bsim_11067_00 : halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LB0LG_1RF1LE_1LG0RD_0RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27689206). vm_cast_no_check (eq_refl (Some true)). Qed.
