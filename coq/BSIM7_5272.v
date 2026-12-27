(* BSIM7_5272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78790165198 ops=30280282 p=12 *)
Lemma bsim_5272_00 : halts (TM_from_str "1RB1LF_1LC1LB_1RD1RC_0LE1RA_---0LA_1LD1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30280298). vm_cast_no_check (eq_refl (Some true)). Qed.
