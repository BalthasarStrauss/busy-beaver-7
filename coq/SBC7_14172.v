(* SBC7_14172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14172_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LC1LA_1RE---_1RC0RG_0LE0RB_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0RC1RA_1LE---_1LC0LG_0RE0LB_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14172_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_0LD1RF_1LE---_0LA0LF_0RG1RB_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14172_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RG_0LE0RC_1RC0LG_0RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LG_0RE0LC_1LC0RG_0LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14172_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RG_0LE1RF_1RC0LG_0RC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_14172_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LE_0LE1RD_1LC0RA_0RD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RE_0RE1LD_1RC0LA_0LD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_14172_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LE_0LE1RD_1LC0RA_1LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RE_0RE1LD_1RC0LA_1RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14172_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_0RE1LA_0LF1RF_1LG0RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_14172_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1LE1RG_1LA0LE_0LB1LD_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD---_1RE1LG_1RA0RE_0RB1RD_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_14172_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1LE1RG_1LA0LE_1LD1LD_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD---_1RE1LG_1RA0RE_1RD1RD_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14172_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0LG_0LE1RC_1LA1LC_0RB---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD0RG_0RE1LC_1RA1RC_0LB---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14172_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0LG_0LE1RD_1LA1LC_0RB---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD0RG_0RE1LD_1RA1RC_0LB---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_14172_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RB_1LE0LG_1LA0RF_0LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD0LB_1RE0RG_1RA0LF_0RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F A [0] [0] [1;0;1;0] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14172_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14172_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14172_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
