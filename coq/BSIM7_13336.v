(* BSIM7_13336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86457836926478 ops=23829519 p=12 *)
Lemma bsim_13336_00 : halts (TM_from_str "1RB---_0RC1RF_1RD0LE_0RE1LD_1LF1RG_0LC0LF_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23829535). vm_cast_no_check (eq_refl (Some true)). Qed.
