(* BSIM7_8918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90955319004 ops=41062124 p=6 *)
Lemma bsim_8918_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_0RA1LD_0LD1RG_0RE1RA_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41062140). vm_cast_no_check (eq_refl (Some true)). Qed.
