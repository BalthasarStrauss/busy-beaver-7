(* BSIM7_18523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19923841083508 ops=20292865 p=12 *)
Lemma bsim_18523_00 : halts (TM_from_str "1RB1RC_1LC1RB_1LG1RD_---0RE_1LF0RA_0LF0LB_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20292881). vm_cast_no_check (eq_refl (Some true)). Qed.
