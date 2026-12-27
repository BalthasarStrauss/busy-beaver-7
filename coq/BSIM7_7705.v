(* BSIM7_7705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76042356728567 ops=28568244 p=12 *)
Lemma bsim_7705_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LA0LD_1RE0LE_1LF0LG_1LA1RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28568260). vm_cast_no_check (eq_refl (Some true)). Qed.
