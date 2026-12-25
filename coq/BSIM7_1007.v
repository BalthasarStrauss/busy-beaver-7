(* BSIM7_1007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93526871422278 ops=36371798 p=12 *)
Lemma bsim_1007_00 : halts (TM_from_str "1RB1RD_1RC1RG_1LD1RF_---1LE_1RB0LE_1RA0RB_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36371814). vm_cast_no_check (eq_refl (Some true)). Qed.
