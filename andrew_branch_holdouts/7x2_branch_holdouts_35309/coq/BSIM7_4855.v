(* BSIM7_4855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6485886507959 ops=58400921 p=8 *)
Lemma bsim_4855_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1RF_0LC1RG_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 58400937). vm_cast_no_check (eq_refl (Some true)). Qed.
