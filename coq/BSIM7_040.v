(* BSIM7_040.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 40) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753134640427 ops=41322465 p=12 *)
Lemma bsim_040_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RD1LE_1LG0LB_1LA---_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322481). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=234245146226330 ops=41411847 p=12 *)
Lemma bsim_040_01 : halts (TM_from_str "1RB1RD_1LC1RG_0LE0LD_0LB0LD_0RF1RE_0RA1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30821408594067 ops=41514163 p=8 *)
Lemma bsim_040_02 : halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1LB1RF_0RA0LA_1RG0RD_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514179). vm_cast_no_check (eq_refl (Some true)). Qed.
