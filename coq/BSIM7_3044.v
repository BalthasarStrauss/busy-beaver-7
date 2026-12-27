(* BSIM7_3044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=394551943044251 ops=34791028 p=12 *)
Lemma bsim_3044_00 : halts (TM_from_str "1RB1RG_1RC1LC_1LD1LE_---0LE_1RF0LB_1RG0LA_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34791044). vm_cast_no_check (eq_refl (Some true)). Qed.
