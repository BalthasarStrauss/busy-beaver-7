(* BSIM7_3973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22845590882098 ops=36284155 p=9 *)
Lemma bsim_3973_00 : halts (TM_from_str "1RB0RA_0RC1RA_1RD1RE_1LE1RF_1LA0LD_0LE0RG_1LC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36284171). vm_cast_no_check (eq_refl (Some true)). Qed.
