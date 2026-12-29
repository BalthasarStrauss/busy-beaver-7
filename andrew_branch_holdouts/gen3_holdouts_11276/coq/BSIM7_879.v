(* BSIM7_879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724195561 ops=48018839 p=12 *)
Lemma bsim_879_00 : halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.
