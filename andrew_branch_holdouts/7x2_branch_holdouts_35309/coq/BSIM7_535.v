(* BSIM7_535.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108743795119 ops=1084169 p=12 *)
Lemma bsim_535_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_0RF1LA_1LG1RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084185). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744136453 ops=1084169 p=12 *)
Lemma bsim_535_01 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_0RF1LA_1LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084185). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=139812865741 ops=1084169 p=12 *)
Lemma bsim_535_02 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RA_0RF1LA_1LG1RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084185). vm_cast_no_check (eq_refl (Some true)). Qed.
