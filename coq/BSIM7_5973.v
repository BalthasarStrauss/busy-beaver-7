(* BSIM7_5973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34546438253389 ops=29273321 p=12 *)
Lemma bsim_5973_00 : halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1LA1LF_1RA0RG_0LF0LD_0RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29273337). vm_cast_no_check (eq_refl (Some true)). Qed.
