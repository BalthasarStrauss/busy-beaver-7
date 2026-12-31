(* BSIM7_17874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3416228690776 ops=25058883 p=12 *)
Lemma bsim_17874_00 : halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RG_0LA0LE_1LD0RA_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25058899). vm_cast_no_check (eq_refl (Some true)). Qed.
