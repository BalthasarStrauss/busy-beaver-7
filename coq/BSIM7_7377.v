(* BSIM7_7377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11729974321501 ops=20163138 p=12 *)
Lemma bsim_7377_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RA1LD_0LE1LG_0RF---_1LB1RA_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20163154). vm_cast_no_check (eq_refl (Some true)). Qed.
