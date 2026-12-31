(* BSIM7_16124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97172427559012 ops=20314283 p=12 *)
Lemma bsim_16124_00 : halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_1LE0RD_1RF0LE_1RA1RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20314299). vm_cast_no_check (eq_refl (Some true)). Qed.
