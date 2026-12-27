(* BSIM7_8395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105153488131130 ops=39450456 p=10 *)
Lemma bsim_8395_00 : halts (TM_from_str "1RB1LC_1LC1LE_0LD1LC_1LE0RB_1RF1LG_0RB0RF_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39450472). vm_cast_no_check (eq_refl (Some true)). Qed.
