(* BSIM7_2101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38483299536373 ops=29867286 p=12 *)
Lemma bsim_2101_00 : halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RE0RF_0RA1RD_1RE0LA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29867302). vm_cast_no_check (eq_refl (Some true)). Qed.
