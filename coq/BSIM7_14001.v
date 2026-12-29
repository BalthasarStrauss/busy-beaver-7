(* BSIM7_14001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33307754351888 ops=23337858 p=10 *)
Lemma bsim_14001_00 : halts (TM_from_str "1RB0RE_0RC1RF_1LD0RG_0LE0LD_1RF1LD_1RA1RB_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23337874). vm_cast_no_check (eq_refl (Some true)). Qed.
