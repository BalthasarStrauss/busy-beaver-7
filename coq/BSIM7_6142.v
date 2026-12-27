(* BSIM7_6142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142179176850456 ops=27923527 p=12 *)
Lemma bsim_6142_00 : halts (TM_from_str "1RB1LE_0RC1RF_1LD0LA_1LA0LE_0LC0RG_0LA1LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27923543). vm_cast_no_check (eq_refl (Some true)). Qed.
