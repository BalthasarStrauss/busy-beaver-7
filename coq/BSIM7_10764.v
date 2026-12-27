(* BSIM7_10764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147908869445 ops=45150295 p=12 *)
Lemma bsim_10764_00 : halts (TM_from_str "1RB0RC_1RC1RA_1LD1LF_0RB1LE_1LG1LA_0LC0LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45150311). vm_cast_no_check (eq_refl (Some true)). Qed.
