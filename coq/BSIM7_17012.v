(* BSIM7_17012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79049166663 ops=23487878 p=12 *)
Lemma bsim_17012_00 : halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_0RE1LC_0RF1LA_0RA1LB_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23487894). vm_cast_no_check (eq_refl (Some true)). Qed.
