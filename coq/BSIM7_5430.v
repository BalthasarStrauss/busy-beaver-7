(* BSIM7_5430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79183015311432 ops=30652253 p=12 *)
Lemma bsim_5430_00 : halts (TM_from_str "1RB0RF_1LC0LD_1LA1LC_1LF1RE_0RD0RE_0LC0LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30652269). vm_cast_no_check (eq_refl (Some true)). Qed.
