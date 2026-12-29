(* BSIM7_12957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=980073135501 ops=21109936 p=9 *)
Lemma bsim_12957_00 : halts (TM_from_str "1RB1RF_1LB0RC_0RA1LD_0LE1LF_1LA0RD_1LE1LG_---0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21109952). vm_cast_no_check (eq_refl (Some true)). Qed.
