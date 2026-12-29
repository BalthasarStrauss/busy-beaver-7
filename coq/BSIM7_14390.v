(* BSIM7_14390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53103241275888 ops=25058444 p=12 *)
Lemma bsim_14390_00 : halts (TM_from_str "1RB0LC_0RC1RA_1RD0RD_1RE0LD_1RF1RB_1LG0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25058460). vm_cast_no_check (eq_refl (Some true)). Qed.
