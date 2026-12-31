(* SBC7_14246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14246_00 : ~halts (TM_from_str "1RB0LF_1LC1LC_0RE0LD_1RC1LE_0LA0RF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RC_0LE0RD_1LC1RE_0RA0LF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14246_01 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LE1RD_1RA0RC_1LA0LD_0RB0LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14246_02 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LD1LB_1RE1LG_0RB1LF_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0RD1RB_1LE1RG_0LB1RF_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14246_03 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LD1RD_0LA0RE_1LF0LG_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0RD1LD_0RA0LE_1RF0RG_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14246_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LD1RD_0LA0RE_1LF1RB_0LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0RD1LD_0RA0LE_1RF1LB_0RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14246_05 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LG1RD_0LA0RE_1LF1RB_0LB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0RG1LD_0RA0LE_1RF1LB_0RB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14246_06 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RB0LD_1LA1RE_1RB0RE_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0LB0RD_1RA1LE_1LB0LE_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14246_07 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RB0LD_1LA1RE_1RB0RE_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0LB0RD_1RA1LE_1LB0LE_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14246_08 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LC_0RE1RE_1RB0RE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RC_0LE1LE_1LB0LE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14246_09 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LD_0LC1LE_0RF0RD_1RB1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RD_0RC1RE_0LF0LD_1LB1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14246_10 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0RD_0LC1RE_1LB0RF_1LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0LD_0RC1LE_1RB0LF_1RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14246_11 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LE0LD_0LC0RD_1RE0RF_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RE0RD_0RC0LD_1LE0LF_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14246_12 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RA0LD_1LE0LG_0RA1LC_1RE0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1LA0RD_1RE0RG_0LA1RC_1LE0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14246_13 : ~halts (TM_from_str "1RB0LF_1LC1LE_---1LD_1LE0RF_0RA0LG_1RE0RE_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_---1RD_1RE0LF_0LA0RG_1LE0LE_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_14246_14 : ~halts (TM_from_str "1RB0LF_1LC1LE_0LA1LD_0LE0LB_1RA0RE_0LG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0RA1RD_0RE0RB_1LA0LE_0RG1LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [0;1;0] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] [0;1;1] [0;0;0;1] 15000%N. Qed.
