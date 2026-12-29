(* BSIM7_7680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11692798773513207 ops=464766696 p=12 *)
Lemma bsim_7680_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LA_0RA0RF_1RE0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766712). vm_cast_no_check (eq_refl (Some true)). Qed.
