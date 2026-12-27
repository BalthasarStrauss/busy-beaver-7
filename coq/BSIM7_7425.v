(* BSIM7_7425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18299985986 ops=21622837 p=7 *)
Lemma bsim_7425_00 : halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_0LC1RF_0RF0LB_1LC---_0RC1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21622853). vm_cast_no_check (eq_refl (Some true)). Qed.
