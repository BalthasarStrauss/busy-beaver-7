(* BSIM7_18732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149516539690 ops=24487708 p=12 *)
Lemma bsim_18732_00 : halts (TM_from_str "1RB1LF_1LC---_0RD1RC_1RE0LC_1LA1RG_0LA0LD_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24487724). vm_cast_no_check (eq_refl (Some true)). Qed.
