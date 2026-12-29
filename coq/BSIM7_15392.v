(* BSIM7_15392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86393574876 ops=22080611 p=12 *)
Lemma bsim_15392_00 : halts (TM_from_str "1RB1LD_1RC1LC_1LA0RF_1LG0LE_1LF1LC_0LA1RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22080627). vm_cast_no_check (eq_refl (Some true)). Qed.
