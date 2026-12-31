(* BSIM7_18842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44637496725093 ops=25119748 p=10 *)
Lemma bsim_18842_00 : halts (TM_from_str "1RB---_0RC0LF_1RD1RC_1RE1RA_1LB0RF_1RA0LG_1LE0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25119764). vm_cast_no_check (eq_refl (Some true)). Qed.
