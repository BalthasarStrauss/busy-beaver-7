(* BSIM7_11965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85324209430604 ops=24721958 p=10 *)
Lemma bsim_11965_00 : halts (TM_from_str "1RB0LC_1RC---_1RD1RG_1LE0RD_0LC0LF_0LA1LD_0RA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24721974). vm_cast_no_check (eq_refl (Some true)). Qed.
