(* BSIM7_13786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35034964846589 ops=21062633 p=12 *)
Lemma bsim_13786_00 : halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_0RF0LC_1LA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21062649). vm_cast_no_check (eq_refl (Some true)). Qed.
