(* BSIM7_5511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325497466384 ops=35311223 p=12 *)
Lemma bsim_5511_00 : halts (TM_from_str "1RB1LA_1RC1RF_1LD0RA_---1LE_1LF1LE_0LG0LC_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35311239). vm_cast_no_check (eq_refl (Some true)). Qed.
