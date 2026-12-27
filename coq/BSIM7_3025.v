(* BSIM7_3025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731022487796 ops=33065193 p=12 *)
Lemma bsim_3025_00 : halts (TM_from_str "1RB1RA_1RC1RF_1LD0RG_---1LE_1LF1LE_0LA0LC_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
