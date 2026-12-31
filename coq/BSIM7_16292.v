(* BSIM7_16292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17738768372308 ops=21129499 p=12 *)
Lemma bsim_16292_00 : halts (TM_from_str "1RB1LC_0LC1LD_0RF1LA_---0LE_1LB0RG_1RG1LE_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21129515). vm_cast_no_check (eq_refl (Some true)). Qed.
