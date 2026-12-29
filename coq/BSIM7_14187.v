(* BSIM7_14187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99311005876688 ops=24392615 p=12 *)
Lemma bsim_14187_00 : halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_0LE0LD_1RF1RB_0RC---_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392631). vm_cast_no_check (eq_refl (Some true)). Qed.
