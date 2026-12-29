(* BSIM7_5478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148301834085 ops=87892321 p=10 *)
Lemma bsim_5478_00 : halts (TM_from_str "1RB1RF_1LC1LD_1LD1RC_0LA0LE_0LG0RC_1RE1LF_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87892337). vm_cast_no_check (eq_refl (Some true)). Qed.
