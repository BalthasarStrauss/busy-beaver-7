(* SBC7_17763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17763_00 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0LD_0LC---_0LG0RF_1RE1LE_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_1RA0RD_0RC---_0RG0LF_1LE1RE_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17763_01 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_0LE0RG_1LF0RC_0LC0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LA0RD_0RE0LG_1RF0LC_0RC0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17763_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RE0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17763_03 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LE0LD_1LF0LA_0RA0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RE0RD_1RF0RA_0LA0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17763_04 : ~halts (TM_from_str "1RB0LA_1RC0LG_1RD---_1LE0LB_1LF1LE_1RA1LG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RG_1LD---_1RE0RB_1RF1RE_1LA1RG_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17763_05 : ~halts (TM_from_str "1RB0LB_0LC---_1RD1RD_0RE1LF_1LF0RC_0LG0LA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LD1LD_0LE1RF_1RF0LC_0RG0RA_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17763_06 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1LC_0RE1RD_0RA1RF_1LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1RC_0LE1LD_0LA1LF_1RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17763_07 : ~halts (TM_from_str "1RB0LB_0LC0LE_1LA0RD_1LB1RB_0RF1RE_1RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_1RA0LD_1RB1LB_0LF1LE_1LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17763_08 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LA0LD_0RE---_1LC0RA_0RG1RF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RA0RD_0LE---_1RC0LA_0LG1LF_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17763_09 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LF1LD_1LE1RG_1LA1LB_0RD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RF1RD_1RE1LG_1RA1RB_0LD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17763_10 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RG1LD_1LE0RC_1LF1LB_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LG1RD_1RE0LC_1RF1RB_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17763_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF1LD_1LA0LG_0LA1LC_0RE1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF1RD_1RA0RG_0RA1RC_0LE1LC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17763_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF1LD_1LA0LG_0LA1RC_0RE1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF1RD_1RA0RG_0RA1LC_0LE1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17763_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF1LD_1LA---_1RG1LD_1LF1LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF1RD_1RA---_1LG1RD_1RF1RE_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17763_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RG1LD_1LE0RC_1LA1LB_---1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LG1RD_1RE0LC_1RA1RB_---1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
