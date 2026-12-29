(* BSIM7_12544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26107827569 ops=35205451 p=8 *)
Lemma bsim_12544_00 : halts (TM_from_str "1RB0RF_1RC0RG_1LD1LA_1RA0LE_1RD1LD_1LC0RD_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35205467). vm_cast_no_check (eq_refl (Some true)). Qed.
