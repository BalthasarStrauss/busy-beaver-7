(* BSIM7_2713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188754088 ops=26164497 p=12 *)
Lemma bsim_2713_00 : halts (TM_from_str "1RB0LE_1RC0RE_1LD1LG_---1LA_1LA0RF_1RG1RE_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164513). vm_cast_no_check (eq_refl (Some true)). Qed.
