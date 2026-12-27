(* BSIM7_4069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8144232006398 ops=27433591 p=8 *)
Lemma bsim_4069_00 : halts (TM_from_str "1RB1RF_1LC0RD_1LD0LB_1RE0LC_0RF0RA_1LB1LG_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27433607). vm_cast_no_check (eq_refl (Some true)). Qed.
