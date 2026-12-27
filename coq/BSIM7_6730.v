(* BSIM7_6730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84318807958 ops=29352821 p=12 *)
Lemma bsim_6730_00 : halts (TM_from_str "1RB1LG_1RC1RA_1LD0LB_1LE1LD_0RF0LB_---1RE_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29352837). vm_cast_no_check (eq_refl (Some true)). Qed.
