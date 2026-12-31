(* SBC7_12502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12502_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0LC1LE_0LD0RF_0LG1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RB0LA_0RC1RE_0RD0LF_0RG1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_02 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_08 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_09 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12502_10 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0LC_1LB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12502_11 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0LF_1LB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_12 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_1RD0LF_1LB0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_13 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_1RD0LF_1LB0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12502_14 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_1RD0LF_1LB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
