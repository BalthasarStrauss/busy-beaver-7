(* BSIM7_407.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516775 ops=34342108 p=7 *)
Lemma bsim_407_00 : halts (TM_from_str "1RB0LG_0LC1RE_0LF0LD_1LA0RD_0RC1LD_1LA---_0LE1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598029334518 ops=48110405 p=12 *)
Lemma bsim_407_01 : halts (TM_from_str "1RB0RA_0RC1LC_0LD0RA_1LE1LB_1RA0LF_0LG---_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
