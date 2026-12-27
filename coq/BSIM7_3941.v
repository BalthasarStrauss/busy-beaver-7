(* BSIM7_3941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72424681572256 ops=25413978 p=10 *)
Lemma bsim_3941_00 : halts (TM_from_str "1RB1RD_0LC1LF_0LF0LD_0RE1RC_1RF---_1LG0RA_1LE1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25413994). vm_cast_no_check (eq_refl (Some true)). Qed.
