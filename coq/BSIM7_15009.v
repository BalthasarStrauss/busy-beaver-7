(* BSIM7_15009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195142397 ops=26166416 p=12 *)
Lemma bsim_15009_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_0RE1LD_0RB1LF_0RG1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
