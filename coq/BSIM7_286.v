(* BSIM7_286.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=598111514464 ops=48110405 p=12 *)
Lemma bsim_286_00 : halts (TM_from_str "1RB1RF_0RC1LC_0LD0RA_1RE0RA_0LF---_0LC1LG_1RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156729302870 ops=58985999 p=12 *)
Lemma bsim_286_01 : halts (TM_from_str "1RB1LC_1LA1LD_0RB0RE_1LA1RD_1LF1RC_1LG0LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58986015). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=167254691050795 ops=60716359 p=12 *)
Lemma bsim_286_02 : halts (TM_from_str "1RB0LC_1RC0RF_1LD1LG_1LF0LE_1LD1LE_1RA0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60716375). vm_cast_no_check (eq_refl (Some true)). Qed.
