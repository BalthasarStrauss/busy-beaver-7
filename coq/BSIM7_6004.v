(* BSIM7_6004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1288191884115 ops=33625573 p=8 *)
Lemma bsim_6004_00 : halts (TM_from_str "1RB0LE_1LC1RF_1LD0LC_0LE0LF_1LA1LC_1LG0RA_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33625589). vm_cast_no_check (eq_refl (Some true)). Qed.
