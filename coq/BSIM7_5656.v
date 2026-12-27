(* BSIM7_5656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23755447356254 ops=35725029 p=12 *)
Lemma bsim_5656_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE1RG_1LB0LB_1RB0RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35725045). vm_cast_no_check (eq_refl (Some true)). Qed.
