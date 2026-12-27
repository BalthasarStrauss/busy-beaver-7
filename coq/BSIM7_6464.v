(* BSIM7_6464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1017857177741 ops=31544609 p=8 *)
Lemma bsim_6464_00 : halts (TM_from_str "1RB1LB_0RC0RD_1LA0LC_1RE0LC_1RF1RG_1LC1RE_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31544625). vm_cast_no_check (eq_refl (Some true)). Qed.
