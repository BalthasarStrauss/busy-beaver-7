(* BSIM7_845.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62030322545 ops=45613213 p=6 *)
Lemma bsim_845_00 : halts (TM_from_str "1RB1RE_0RC1RD_1LD0LA_1RE0LF_0LG1RF_1LG0RA_---1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45613229). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72903327017405 ops=45634799 p=6 *)
Lemma bsim_845_01 : halts (TM_from_str "1RB0RA_1LC0RF_0RE0LD_0LB0LF_1RF1RE_0RA0LG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45634815). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=429084689496049 ops=45854743 p=8 *)
Lemma bsim_845_02 : halts (TM_from_str "1RB0RA_0LC1RA_0LF1RD_1LE---_1LC1LB_0LG0RE_1LA1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45854759). vm_cast_no_check (eq_refl (Some true)). Qed.
