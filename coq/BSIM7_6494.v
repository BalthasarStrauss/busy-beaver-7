(* BSIM7_6494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34910214892279 ops=21477355 p=12 *)
Lemma bsim_6494_00 : halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_1RF0LE_1LA1LD_---0RC_0LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21477371). vm_cast_no_check (eq_refl (Some true)). Qed.
