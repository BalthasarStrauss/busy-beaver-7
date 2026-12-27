(* BSIM7_3603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=229206886918 ops=39187070 p=12 *)
Lemma bsim_3603_00 : halts (TM_from_str "1RB1LF_1RC1LC_0LD0RE_0RB1LE_0LA1RA_1LG0LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39187086). vm_cast_no_check (eq_refl (Some true)). Qed.
