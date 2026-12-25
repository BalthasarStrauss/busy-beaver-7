(* BSIM7_600.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232704740794 ops=57699835 p=12 *)
Lemma bsim_600_00 : halts (TM_from_str "1RB0RE_1RC1RA_0RD1LF_0LE1RA_1LC1LD_0LG0LA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57699851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117673520048 ops=57803498 p=12 *)
Lemma bsim_600_01 : halts (TM_from_str "1RB0LE_1RC1RA_1LD0RE_0RC1LD_0RF1LA_1RG1LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57803514). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=238858200584 ops=58001827 p=12 *)
Lemma bsim_600_02 : halts (TM_from_str "1RB1LE_0RC0RF_1RD1RE_1LE1RB_1LA0LD_---1RG_1RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58001843). vm_cast_no_check (eq_refl (Some true)). Qed.
