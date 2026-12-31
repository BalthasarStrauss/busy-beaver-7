(* BSIM7_17529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36488247812993 ops=20173556 p=8 *)
Lemma bsim_17529_00 : halts (TM_from_str "1RB1LG_1RC1RA_1RD0RB_1LE0LC_---1LF_0LA1LF_0LD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20173572). vm_cast_no_check (eq_refl (Some true)). Qed.
