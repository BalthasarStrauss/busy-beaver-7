(* BSIM7_12618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44915719130200 ops=20386962 p=7 *)
Lemma bsim_12618_00 : halts (TM_from_str "1RB1RF_1LC1LE_1LD0LC_0RB1LG_1RA0RC_0RE0RB_---0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20386978). vm_cast_no_check (eq_refl (Some true)). Qed.
