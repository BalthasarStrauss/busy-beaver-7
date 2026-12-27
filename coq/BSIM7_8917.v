(* BSIM7_8917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90919314818 ops=41062124 p=6 *)
Lemma bsim_8917_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RD_0RA1LD_0LD0RG_0RE1RA_1LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41062140). vm_cast_no_check (eq_refl (Some true)). Qed.
