(* BSIM7_2379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25613667989 ops=14799229 p=6 *)
Lemma bsim_2379_00 : halts (TM_from_str "1RB0LF_0LC---_1RE1LD_1LC0LA_0LF0RE_0RC1LG_0LD0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 14799245). vm_cast_no_check (eq_refl (Some true)). Qed.
