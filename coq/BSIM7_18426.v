(* BSIM7_18426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53262105870 ops=21218910 p=12 *)
Lemma bsim_18426_00 : halts (TM_from_str "1RB1RC_0LC1RE_0RA1LD_1LC1RE_1RF1LF_---0LG_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21218926). vm_cast_no_check (eq_refl (Some true)). Qed.
