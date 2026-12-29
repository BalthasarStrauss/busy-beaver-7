(* BSIM7_14018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75145007339410 ops=23445663 p=12 *)
Lemma bsim_14018_00 : halts (TM_from_str "1RB1RF_1RC1RG_1LD0RF_0LF1LE_1LC0RF_1RA0LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23445679). vm_cast_no_check (eq_refl (Some true)). Qed.
