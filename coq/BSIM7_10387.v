(* BSIM7_10387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103941717324 ops=44334339 p=12 *)
Lemma bsim_10387_00 : halts (TM_from_str "1RB1RC_1LB1RA_0LD0RE_1LG1LC_---1RF_1RD0LD_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44334355). vm_cast_no_check (eq_refl (Some true)). Qed.
