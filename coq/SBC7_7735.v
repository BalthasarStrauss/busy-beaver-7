(* SBC7_7735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_7735_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_0LA1RE_0LC0RF_0RD1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RG_0RA1LE_0RC0LF_0LD1LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7735_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_1LE0RD_1RF0LA_0RC1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RG_1RE0LD_1LF0RA_0LC1LD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7735_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_1LE0RD_1RF0LA_1LA1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RG_1RE0LD_1LF0RA_1RA1LD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7735_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0RD_0LA1RE_---0RF_0RG1RF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0LD_0RA1LE_---0LF_0LG1LF_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_7735_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0RD_0LA1RE_---0RF_0RG1RF_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0LD_0RA1LE_---0LF_0LG1LF_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7735_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0RD_0LA1RE_---0RF_0RG1RF_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0LD_0RA1LE_---0LF_0LG1LF_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7735_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD0LG_1RE0LF_1LF1RF_0RD1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RD0RG_1LE0RF_1RF1LF_0LD1RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7735_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RD0LF_1LG1LE_1RC---_0LG0RE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0LD0RF_1RG1RE_1LC---_0RG0LE_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7735_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RD0RA_1LF1RE_0RC1LC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0LD0LA_1RF1LE_0LC1RC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7735_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RD0RD_1LF1RE_0RC1LC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0LD0LD_1RF1LE_0LC1RC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7735_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RD0RE_1LF1RE_0RC1LC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0LD0LE_1RF1LE_0LC1RC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7735_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LG_---0RE_0RF1RE_1LB1LF_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0RG_---0LE_0LF1LE_1RB1RF_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7735_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0RF_---1LE_1RC0LG_1RB1RE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0LF_---1RE_1LC0RG_1LB1LE_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7735_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0RF_---1LE_1RC0LG_1RC1RE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0LF_---1RE_1LC0RG_1LC1LE_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7735_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0RF_---1LE_1RC0LG_1RC1RE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0LF_---1RE_1LC0RG_1LC1LE_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
