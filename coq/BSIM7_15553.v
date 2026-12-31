(* BSIM7_15553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6281773568378 ops=21852341 p=8 *)
Lemma bsim_15553_00 : halts (TM_from_str "1RB---_1LC0LC_1RD1LB_1LC0LE_1RF1RE_0RA1RG_1RB0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21852357). vm_cast_no_check (eq_refl (Some true)). Qed.
