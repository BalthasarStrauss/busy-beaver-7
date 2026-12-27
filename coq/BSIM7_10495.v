(* BSIM7_10495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57124025707395 ops=44708270 p=12 *)
Lemma bsim_10495_00 : halts (TM_from_str "1RB0RF_1RC0RG_0RD1RF_1RE0LF_1LD0RA_1LD0LD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44708286). vm_cast_no_check (eq_refl (Some true)). Qed.
