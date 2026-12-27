(* BSIM7_7173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224896 ops=31033379 p=12 *)
Lemma bsim_7173_00 : halts (TM_from_str "1RB1LF_0LC1RE_0RG1LD_1LA0LA_---0RA_0LC1RG_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
