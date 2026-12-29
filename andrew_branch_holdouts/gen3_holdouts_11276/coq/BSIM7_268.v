(* BSIM7_268.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767250 ops=907439 p=12 *)
Lemma bsim_268_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=32316767234 ops=907439 p=12 *)
Lemma bsim_268_01 : ~ halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907439 p=12 *)
Lemma bsim_268_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.
