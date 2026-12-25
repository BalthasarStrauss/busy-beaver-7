(* BSIM7_785.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855785628832 ops=43238892 p=12 *)
Lemma bsim_785_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RA0LC_1RF1RG_1LA1RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43238908). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107393680034 ops=43273772 p=12 *)
Lemma bsim_785_01 : halts (TM_from_str "1RB0LF_1LC0RD_1RF1LD_1RE0RA_1RG0RC_1LA1LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43273788). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=195204345555790 ops=43311801 p=12 *)
Lemma bsim_785_02 : halts (TM_from_str "1RB1LC_0LA0RG_1LD---_0LE1LD_0LF1RC_1LA1LG_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43311817). vm_cast_no_check (eq_refl (Some true)). Qed.
