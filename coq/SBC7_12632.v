(* SBC7_12632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12632_00 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA0RD_1RE1LB_0RF1LB_1LC1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA0LD_1LE1RB_0LF1RB_1RC1LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12632_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RE0LD_1LE---_1RF0RA_1LC1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0LE0RD_1RE---_1LF0LA_1RC1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12632_02 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12632_03 : ~halts (TM_from_str "1RB1LG_0RC---_1LB1RD_1LC0RE_1RF0RB_1LG1RD_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12632_04 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0RE0LF_0LA1LF_0LA0RE_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0LE0RF_0RA1RF_0RA0LE_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_12632_05 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LD0RE_1LE0RC_1RA1LF_1RD1LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0RD0LE_1RE0LC_1LA1RF_1LD1RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12632_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_0RA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_0LA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12632_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RD_0RE1RB_0LF1LF_0LA---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LD_0LE1LB_0RF1RF_0RA---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12632_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RA_1LE0LD_1LF1LC_1RE0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD0LA_1RE0RD_1RF1RC_1LE0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12632_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RF_0RE---_1LF0RA_0LA1LB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD0LF_0LE---_1RF0LA_0RA1RB_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12632_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0LD_0RE---_0RF1LF_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0RD_0LE---_0LF1RF_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12632_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RE_1LE1LA_0LF0LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0LE_1RE1RA_0RF0RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12632_12 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_1LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_1RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12632_13 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RB_1LE1RB_0LF---_0LA0LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LB_1RE1LB_0RF---_0RA0RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12632_14 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1LB_0LF---_0LA0LE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1RB_0RF---_0RA0RE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
