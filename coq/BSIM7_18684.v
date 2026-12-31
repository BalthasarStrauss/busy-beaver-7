(* BSIM7_18684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7621458391661 ops=23693949 p=8 *)
Lemma bsim_18684_00 : halts (TM_from_str "1RB---_0RC1RF_0LC0LD_1RA1RE_1LC0RG_1RD1RE_0RE1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23693965). vm_cast_no_check (eq_refl (Some true)). Qed.
