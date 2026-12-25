(* BSIM7_247.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1580011620651 ops=22927192 p=12 *)
Lemma bsim_247_00 : halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LB1LF_1RG1RA_0LB---_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22927208). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=236857107340450 ops=26042372 p=12 *)
Lemma bsim_247_01 : halts (TM_from_str "1RB1LG_0RC0RD_1LA0RE_1LE---_0RF1RC_0LA0LG_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26042388). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17787735971333 ops=34308212 p=12 *)
Lemma bsim_247_02 : halts (TM_from_str "1RB0RD_1LC0RA_---0LD_0LE1LF_1RA0LG_1RA1LC_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34308228). vm_cast_no_check (eq_refl (Some true)). Qed.
