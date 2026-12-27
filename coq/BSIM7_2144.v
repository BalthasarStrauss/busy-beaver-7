(* BSIM7_2144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120566063830 ops=30373953 p=12 *)
Lemma bsim_2144_00 : halts (TM_from_str "1RB1LE_1RC1RF_1LD0LC_---0LE_1LA0LB_0RG0RC_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30373969). vm_cast_no_check (eq_refl (Some true)). Qed.
