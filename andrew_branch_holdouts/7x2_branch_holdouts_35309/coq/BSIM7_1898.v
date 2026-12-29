(* BSIM7_1898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859745726623 ops=7293472 p=12 *)
Lemma bsim_1898_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7293488). vm_cast_no_check (eq_refl (Some true)). Qed.
