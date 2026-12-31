(* BSIM7_16035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64683057109906 ops=27896483 p=12 *)
Lemma bsim_16035_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0LA_1RE0LA_1RF0RB_1LC0RG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27896499). vm_cast_no_check (eq_refl (Some true)). Qed.
