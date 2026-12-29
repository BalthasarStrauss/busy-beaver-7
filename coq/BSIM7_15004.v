(* BSIM7_15004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36123735058 ops=26164533 p=12 *)
Lemma bsim_15004_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RE1LD_1LE1LC_1RF1LA_0RG1RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164549). vm_cast_no_check (eq_refl (Some true)). Qed.
