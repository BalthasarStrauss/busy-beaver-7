(* BSIM7_1760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10712852274172 ops=25955290 p=12 *)
Lemma bsim_1760_00 : halts (TM_from_str "1RB0LE_1RC0LC_0RD0RF_1LE---_1LA1LE_1RG1RB_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25955306). vm_cast_no_check (eq_refl (Some true)). Qed.
