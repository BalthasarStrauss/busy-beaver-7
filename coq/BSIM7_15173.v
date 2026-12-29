(* BSIM7_15173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81730336825 ops=26188152 p=12 *)
Lemma bsim_15173_00 : halts (TM_from_str "1RB0LB_1RC1LA_0RD1LE_1RE1LD_1LC1RF_0RG0RB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26188168). vm_cast_no_check (eq_refl (Some true)). Qed.
