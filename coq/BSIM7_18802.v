(* BSIM7_18802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66694491657210 ops=24902582 p=9 *)
Lemma bsim_18802_00 : halts (TM_from_str "1RB1RG_1LC0LB_0RD0LC_1LB1RE_1RF1LE_0RA0RD_---0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24902598). vm_cast_no_check (eq_refl (Some true)). Qed.
