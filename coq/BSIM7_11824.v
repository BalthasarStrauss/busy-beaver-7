(* BSIM7_11824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56153614553583 ops=27485908 p=10 *)
Lemma bsim_11824_00 : halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA0RG_0RB1LA_---1LC_1RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27485924). vm_cast_no_check (eq_refl (Some true)). Qed.
