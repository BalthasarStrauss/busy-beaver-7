(* BSIM7_3549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081393687158 ops=31098899 p=12 *)
Lemma bsim_3549_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA1RE_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31098915). vm_cast_no_check (eq_refl (Some true)). Qed.
