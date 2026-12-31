(* BSIM7_16978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17218943950804 ops=20725033 p=4 *)
Lemma bsim_16978_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0LE_1RE0RF_1LA1RD_1RG0RC_---0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 20725049). vm_cast_no_check (eq_refl (Some true)). Qed.
