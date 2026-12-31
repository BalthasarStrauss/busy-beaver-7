(* BSIM7_16001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512632392088 ops=24460213 p=8 *)
Lemma bsim_16001_00 : halts (TM_from_str "1RB0RC_1LC0RA_0RF1LD_0LE1LE_1LB0LG_1LA0LF_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24460229). vm_cast_no_check (eq_refl (Some true)). Qed.
