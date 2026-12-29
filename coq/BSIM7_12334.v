(* BSIM7_12334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256144474047 ops=29592086 p=8 *)
Lemma bsim_12334_00 : halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LE0RB_1LA1LF_1LB---_1LA1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29592102). vm_cast_no_check (eq_refl (Some true)). Qed.
