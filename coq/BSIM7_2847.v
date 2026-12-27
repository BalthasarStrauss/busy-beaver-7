(* BSIM7_2847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26161723684 ops=35740816 p=8 *)
Lemma bsim_2847_00 : halts (TM_from_str "1RB1RG_1RC0LF_1RD0RF_0LE1LC_1LB1LE_0RA0LE_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35740832). vm_cast_no_check (eq_refl (Some true)). Qed.
