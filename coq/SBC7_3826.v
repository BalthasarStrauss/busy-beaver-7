(* SBC7_3826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3826_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG1RD_1LE0RE_0RB0LF_1LA0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3826_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG1RD_1LE1RF_0LC1RA_0RB1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3826_02 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LD0RC_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RD0LC_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3826_03 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0LD_1LE---_1RF0LG_1LC0RB_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LE0RD_1RE---_1LF0RG_1RC0LB_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3826_04 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0RD_0LC---_1RF1LB_1LG1RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LE0LD_0RC---_1LF1RB_1RG1LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3826_05 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0RD_0LC---_1RF1LD_1LG1RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LE0LD_0RC---_1LF1RD_1RG1LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3826_06 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RG0LD_0LE0RE_1LA1LB_0RC---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LG0RD_0RE0LE_1RA1RB_0LC---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3826_07 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RG0LD_0LE1RE_1LA1LB_0RC---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LG0RD_0RE1LE_1RA1RB_0LC---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3826_08 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LB1RD_0RE0LC_0RC0LA_1LG---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RB1LD_0LE0RC_0LC0RA_1RG---_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3826_09 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LB1RD_0RE0RE_0RC0LA_1LG---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RB1LD_0LE0LE_0LC0RA_1RG---_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3826_10 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LE0RD_1RC1RB_1LA1LF_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RE0LD_1LC1LB_1RA1RF_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3826_11 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LE0RD_1RC1RB_1LD1LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RE0LD_1LC1LB_1RD1RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_3826_12 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RB0RD_0RE---_1LF1RC_0LG0LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1LB0LD_0LE---_1RF1LC_0RG0RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_3826_13 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RB0RD_0RE---_1LF1RC_0LG0RA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1LB0LD_0LE---_1RF1LC_0RG0LA_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_3826_14 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RB0RD_0RE---_1LF1RC_0LG0RC_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1LB0LD_0LE---_1RF1LC_0RG0LC_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
