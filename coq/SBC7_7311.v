(* SBC7_7311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7311_00 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0RA_1LE0LG_1RF1LF_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0LA_1RE0RG_1LF1RF_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7311_01 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0RA_1LE0LG_1RF1LF_0LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0LA_1RE0RG_1LF1RF_0RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7311_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD1LC_0LE0LB_0LF1RG_1LG---_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD1RC_0RE0RB_0RF1LG_1RG---_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7311_03 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LA---_1LD0RF_0RG1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RA---_1RD0LF_0LG1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7311_04 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LA---_1LD0RF_0RG1LA_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RA---_1RD0LF_0LG1RA_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7311_05 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LA---_1RF0LB_0RG0RE_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RA---_1LF0RB_0LG0LE_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7311_06 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LA0RG_1LD1RF_0LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RA0LG_1RD1LF_0RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_7311_07 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF0LD_1LA1RG_0LF1RF_1LD0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RF0RD_1RA1LG_0RF1LF_1RD0LE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_7311_08 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LG0LD_1RA1LD_1RF0LB_1RB0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7311_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RB0LD_1LA1LC_1RF0LA_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0LB0RD_1RA1RC_1LF0RA_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7311_10 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RB0LD_1LA1LC_1RF0LA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0LB0RD_1RA1RC_1LF0RA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7311_11 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RB0LD_1LA1LC_1RF0LG_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0LB0RD_1RA1RC_1LF0RG_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7311_12 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RD1RD_0RF0LE_0LA1RC_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7311_13 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RG0LD_0LE0RB_1LA1LF_0LC---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0LG0RD_0RE0LB_1RA1RF_0RC---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=101 *)
Lemma sbc7_7311_14 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RG0LD_1LA---_0RF0LC_0LC0LB_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0LG0RD_1RA---_0LF0RC_0RC0RB_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1] 15000%N. Qed.
