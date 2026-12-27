(* BSIM7_6839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=180314047580 ops=25627929 p=12 *)
Lemma bsim_6839_00 : ~ halts (TM_from_str "1RB0LF_0RC0LC_1LD0RG_1LE1LC_1RA0RB_0RE1LA_1RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 25627945). vm_cast_no_check (eq_refl (Some false)). Qed.
