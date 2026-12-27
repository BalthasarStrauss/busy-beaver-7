(* BSIM7_6396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72439186629 ops=23140793 p=12 *)
Lemma bsim_6396_00 : halts (TM_from_str "1RB1RG_1LC1LG_---0LD_1LE1RE_0RF1LB_1RD1RF_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23140809). vm_cast_no_check (eq_refl (Some true)). Qed.
