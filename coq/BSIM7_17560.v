(* BSIM7_17560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4784284053670 ops=23897923 p=6 *)
Lemma bsim_17560_00 : halts (TM_from_str "1RB0LF_1RC0RA_1RD1RA_1RE0RF_1RF---_1LA0LG_0LC0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23897939). vm_cast_no_check (eq_refl (Some true)). Qed.
