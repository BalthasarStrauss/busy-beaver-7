(* BSIM7_7793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55834598490 ops=475601432 p=12 *)
Lemma bsim_7793_00 : halts (TM_from_str "1RB1LE_1RC1LB_0LD0RG_1RF1LE_---1LF_1LC0LF_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 475601448). vm_cast_no_check (eq_refl (Some true)). Qed.
