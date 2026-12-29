(* BSIM7_4286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746929974 ops=48019554 p=12 *)
Lemma bsim_4286_00 : halts (TM_from_str "1RB1RF_0LC1RE_1RD0RD_1LB---_0RG0LF_1RA1LE_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
