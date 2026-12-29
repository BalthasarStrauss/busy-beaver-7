(* BSIM7_13246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2408028588181 ops=37997805 p=6 *)
Lemma bsim_13246_00 : halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RF_1LA1LE_1RG0LD_1RA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37997821). vm_cast_no_check (eq_refl (Some true)). Qed.
