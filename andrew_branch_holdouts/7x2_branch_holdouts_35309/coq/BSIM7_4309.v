(* BSIM7_4309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746929974 ops=48019554 p=12 *)
Lemma bsim_4309_00 : halts (TM_from_str "1RB1RF_1LC1RE_1RD0RD_---1LB_0RG0LF_1RA1LE_0LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
