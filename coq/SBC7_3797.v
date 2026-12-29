(* SBC7_3797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_00 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RA_1LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LA_1RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RG_1LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LG_1RD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RG_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LG_1RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RG_1LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LG_1RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_3797_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1LG_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1RG_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_3797_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RC_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LC_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RC_1LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LC_1RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RC_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LC_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RG_1LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LG_1RD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3797_10 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RG_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LG_1RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_3797_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RG_1LD1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LG_1RD1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3797_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LE0RD_0RB---_1RF0RC_1LA0LG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3797_13 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LE0RD_0RB0LG_1RD1RF_1LA1RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3797_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LE0RD_0RB1LA_1RC1RF_1LA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
