(* BSIM7_13067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52379212705718 ops=34270742 p=10 *)
Lemma bsim_13067_00 : halts (TM_from_str "1RB1LC_1LC0RA_1LD0LC_1RE1LG_1LD0RF_1RE0RF_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34270758). vm_cast_no_check (eq_refl (Some true)). Qed.
