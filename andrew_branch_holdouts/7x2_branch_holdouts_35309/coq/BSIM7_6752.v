(* BSIM7_6752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10351332034 ops=196885044 p=11 *)
Lemma bsim_6752_00 : halts (TM_from_str "1RB---_1LC1RG_1RD0LC_0LE0RE_1RF1LD_1RB1RC_0RD1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 196885060). vm_cast_no_check (eq_refl (Some true)). Qed.
