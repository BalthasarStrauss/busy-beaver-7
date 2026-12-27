(* BSIM7_4803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32578284640141 ops=26796193 p=12 *)
Lemma bsim_4803_00 : halts (TM_from_str "1RB1LA_0RC0RA_1RD1RG_1LE1RF_0RB1LD_1LA0LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26796209). vm_cast_no_check (eq_refl (Some true)). Qed.
