(* BSIM7_7125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51206000138801 ops=25217701 p=12 *)
Lemma bsim_7125_00 : halts (TM_from_str "1RB0RF_0RC0RA_1LD0RD_0LE---_1LA1LE_1RG0LD_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25217717). vm_cast_no_check (eq_refl (Some true)). Qed.
