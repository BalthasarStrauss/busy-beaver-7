(* BSIM7_4585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57826914054768 ops=29450417 p=12 *)
Lemma bsim_4585_00 : halts (TM_from_str "1RB0LC_0RC1LF_1RD1RB_1LE1RF_1LA0LE_---0LG_1RG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29450433). vm_cast_no_check (eq_refl (Some true)). Qed.
