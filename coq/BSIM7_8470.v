(* BSIM7_8470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218427681662399 ops=40017450 p=12 *)
Lemma bsim_8470_00 : halts (TM_from_str "1RB1RD_1LC1LD_1LA0LC_0LE1RA_0RB0RF_0RE1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40017466). vm_cast_no_check (eq_refl (Some true)). Qed.
