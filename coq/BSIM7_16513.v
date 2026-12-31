(* BSIM7_16513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65957691574 ops=22101204 p=12 *)
Lemma bsim_16513_00 : halts (TM_from_str "1RB1LC_1RC1RF_0LD1RG_---1LE_1LA0LB_0RB0LC_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22101220). vm_cast_no_check (eq_refl (Some true)). Qed.
