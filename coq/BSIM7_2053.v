(* BSIM7_2053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528666577826 ops=29471573 p=12 *)
Lemma bsim_2053_00 : halts (TM_from_str "1RB0LE_1LC0RB_0RD0LD_1LA1RB_1RF1LG_0LD0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
