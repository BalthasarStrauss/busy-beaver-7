(* BSIM7_4120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47018296414163 ops=33805238 p=12 *)
Lemma bsim_4120_00 : halts (TM_from_str "1RB1LF_0RC1RG_1LD0RD_1LE0LA_1LA1RF_0LC0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33805254). vm_cast_no_check (eq_refl (Some true)). Qed.
