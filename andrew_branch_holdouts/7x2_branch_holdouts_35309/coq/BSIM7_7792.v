(* BSIM7_7792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=344332956171726 ops=474990623 p=8 *)
Lemma bsim_7792_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1RF_0LC0RG_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 474990639). vm_cast_no_check (eq_refl (Some true)). Qed.
