(* BSIM7_6878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19766830212 ops=224574855 p=12 *)
Lemma bsim_6878_00 : halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RE0LB_0RC1RG_1RB0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 224574871). vm_cast_no_check (eq_refl (Some true)). Qed.
