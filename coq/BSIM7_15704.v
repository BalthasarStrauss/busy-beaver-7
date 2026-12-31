(* BSIM7_15704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23220160202 ops=27139742 p=12 *)
Lemma bsim_15704_00 : halts (TM_from_str "1RB0LB_1LC1LG_---1LD_0LE1LA_0RF1RG_1RF1RB_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139758). vm_cast_no_check (eq_refl (Some true)). Qed.
