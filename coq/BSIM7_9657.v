(* BSIM7_9657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=539858408204 ops=29861161 p=8 *)
Lemma bsim_9657_00 : halts (TM_from_str "1RB0RA_1RC1RD_1LD1RF_1RA0LE_1LC0LC_1LE0RG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29861177). vm_cast_no_check (eq_refl (Some true)). Qed.
