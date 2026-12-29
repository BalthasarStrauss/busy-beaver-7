(* BSIM7_12768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19455389633101 ops=20408504 p=9 *)
Lemma bsim_12768_00 : halts (TM_from_str "1RB0LG_0RC0RF_0RD0RF_1LD0RE_---1RF_1LA1RA_0LF1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20408520). vm_cast_no_check (eq_refl (Some true)). Qed.
