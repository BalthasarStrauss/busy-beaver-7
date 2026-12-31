(* SBC7_13722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13722_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1RF_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1LF_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13722_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RF0RD_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LF0LD_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13722_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RF1RF_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LF1LF_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13722_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE0RA_0RB1LC_---1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE0LA_0LB1RC_---1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13722_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LG_0RG1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RG_0LG1LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13722_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LC_1RE1LE_0RC0RA_0RG---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13722_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LD_1LE0RC_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD0RD_1RE0LC_1RA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13722_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE0LD_1LC---_0LF0LA_1RE0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE0RD_1RC---_0RF0RA_1LE0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13722_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_0LC---_1RB0LG_0RA1RG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE1RD_0RC---_1LB0RG_0LA1LG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13722_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF0LD_1LE0RA_1LA0LG_1RB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF0RD_1RE0LA_1RA0RG_1LB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13722_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE0RA_0LB0LC_0LG1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_1RE0LA_0RB0RC_0RG1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=111 d1=110 d1a=1 *)
Lemma sbc7_13722_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LD_1LE0LB_1RF---_0RG1RE_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0] [1] [1;1;1] [1;1;0] [0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13722_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LD_1LE0RA_1LA0LG_1LC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RD_1RE0LA_1RA0RG_1RC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13722_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LD_1LE0RA_1LA0LG_1LC0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RD_1RE0LA_1RA0RG_1RC0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13722_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE0RA_1LA0LG_1RB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE0LA_1RA0RG_1LB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
