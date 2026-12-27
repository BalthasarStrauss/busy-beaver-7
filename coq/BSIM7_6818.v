(* BSIM7_6818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22949021452671 ops=23472097 p=12 *)
Lemma bsim_6818_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1RD_1RA0RE_1RF1LF_1LA1RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23472113). vm_cast_no_check (eq_refl (Some true)). Qed.
