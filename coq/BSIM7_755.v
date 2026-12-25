(* BSIM7_755.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66583137415618 ops=36517480 p=8 *)
Lemma bsim_755_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_1RG1LB_0RC1RF_0RC0RC_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36517496). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29420109724 ops=36913456 p=4 *)
Lemma bsim_755_01 : halts (TM_from_str "1RB1RB_1RC0RB_1LD0RA_0LG0LE_1LF0LB_1RC1LD_---0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36913472). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108331746269590 ops=37140656 p=12 *)
Lemma bsim_755_02 : halts (TM_from_str "1RB0LG_0LB1RC_1LD0RC_1LA0LE_1LF1LC_0LD1RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37140672). vm_cast_no_check (eq_refl (Some true)). Qed.
