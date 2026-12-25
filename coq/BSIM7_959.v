(* BSIM7_959.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=498798924261 ops=22958835 p=6 *)
Lemma bsim_959_00 : halts (TM_from_str "1RB---_0RC0RD_1RD1LF_1LE0RB_1LE1LC_1RF0LG_1LA1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22958851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19791280867024 ops=22977218 p=12 *)
Lemma bsim_959_01 : halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0LE0LD_0LF1LD_1RG---_1LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22977234). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20761042158684 ops=23090547 p=8 *)
Lemma bsim_959_02 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0LD_1RF1LC_0LA0RF_1RG0RA_---0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23090563). vm_cast_no_check (eq_refl (Some true)). Qed.
