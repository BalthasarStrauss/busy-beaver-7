(* BSIM7_14893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32819402231982 ops=25970063 p=12 *)
Lemma bsim_14893_00 : halts (TM_from_str "1RB1RC_0RC1RF_1LD0RA_0LE0LD_0RA1LD_1LA0RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25970079). vm_cast_no_check (eq_refl (Some true)). Qed.
