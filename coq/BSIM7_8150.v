(* BSIM7_8150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131663445865170 ops=36708841 p=7 *)
Lemma bsim_8150_00 : halts (TM_from_str "1RB1LB_0LC0RF_0LE1RD_1LA1LG_0LD0LE_1RG0RF_0RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36708857). vm_cast_no_check (eq_refl (Some true)). Qed.
