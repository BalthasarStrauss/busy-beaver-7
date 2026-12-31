(* BSIM7_16216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20018218318465 ops=20924981 p=12 *)
Lemma bsim_16216_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LD1LE_0LA1LD_---0RF_1LA0RG_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20924997). vm_cast_no_check (eq_refl (Some true)). Qed.
