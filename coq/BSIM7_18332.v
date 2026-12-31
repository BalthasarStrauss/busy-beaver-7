(* BSIM7_18332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13127833476976 ops=22844164 p=12 *)
Lemma bsim_18332_00 : halts (TM_from_str "1RB0RD_1RC1LB_1RD1RE_0LB0RD_1LG0LF_0LA1LE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844180). vm_cast_no_check (eq_refl (Some true)). Qed.
