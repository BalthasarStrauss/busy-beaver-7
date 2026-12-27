(* BSIM7_4532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55450462063 ops=22525855 p=12 *)
Lemma bsim_4532_00 : halts (TM_from_str "1RB1LG_1RC1RF_0LD0RB_---1LE_1LA0LB_0LC0RE_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525871). vm_cast_no_check (eq_refl (Some true)). Qed.
