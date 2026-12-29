(* BSIM7_14489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26057995396606 ops=25206564 p=12 *)
Lemma bsim_14489_00 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0RA_1RE0LD_1RA0RF_1LC1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25206580). vm_cast_no_check (eq_refl (Some true)). Qed.
