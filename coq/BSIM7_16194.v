(* BSIM7_16194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=24005226411 ops=20782014 p=12 *)
Lemma bsim_16194_00 : ~ halts (TM_from_str "1RB1LF_1LC0RA_1RE1LD_0LC1RE_1RF0RC_1LG1RE_---1LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20782030). vm_cast_no_check (eq_refl (Some false)). Qed.
