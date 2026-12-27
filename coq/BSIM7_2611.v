(* BSIM7_2611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51942057161 ops=29806102 p=12 *)
Lemma bsim_2611_00 : halts (TM_from_str "1RB1LC_0LC0RE_0LD1LB_1RE0LF_0RA0RE_1RE1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29806118). vm_cast_no_check (eq_refl (Some true)). Qed.
