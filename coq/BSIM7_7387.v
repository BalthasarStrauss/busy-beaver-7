(* BSIM7_7387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8158678171007 ops=20780098 p=8 *)
Lemma bsim_7387_00 : halts (TM_from_str "1RB0LD_1LC0LF_---1RD_1LF1RE_1LA1RG_1RE1LB_0RE1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20780114). vm_cast_no_check (eq_refl (Some true)). Qed.
