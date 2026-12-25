(* BSIM7_275.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=271285146376514 ops=74765347 p=12 *)
Lemma bsim_275_00 : halts (TM_from_str "1RB1LC_1LA1RE_1LD0RE_1LA0LA_0RC1RF_0RG0RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74765363). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=340395842023 ops=75273963 p=12 *)
Lemma bsim_275_01 : halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1LE_1LD0RF_1RB1RE_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75273979). vm_cast_no_check (eq_refl (Some true)). Qed.
