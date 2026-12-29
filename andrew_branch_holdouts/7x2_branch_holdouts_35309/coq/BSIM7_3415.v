(* BSIM7_3415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76621821399578 ops=30609552 p=12 *)
Lemma bsim_3415_00 : halts (TM_from_str "1RB0RA_1LC1LG_1RA0LD_0LE1LF_0RF0RC_1LB---_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30609568). vm_cast_no_check (eq_refl (Some true)). Qed.
