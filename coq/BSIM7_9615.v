(* BSIM7_9615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52313755339872 ops=24707441 p=12 *)
Lemma bsim_9615_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA0RA_1RE0LD_0LA1RF_0RC0RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24707457). vm_cast_no_check (eq_refl (Some true)). Qed.
