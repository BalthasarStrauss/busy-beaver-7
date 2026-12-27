(* BSIM7_7784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37068512811778 ops=30502888 p=12 *)
Lemma bsim_7784_00 : halts (TM_from_str "1RB0RC_1RC0RF_1RD1LE_0LE0LD_1RE1RF_1LG0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30502904). vm_cast_no_check (eq_refl (Some true)). Qed.
