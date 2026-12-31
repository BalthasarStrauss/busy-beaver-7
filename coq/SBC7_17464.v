(* SBC7_17464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17464_00 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_1RE---_1LB1RF_1RG1LG_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_1LE---_1RB1LF_1LG1RG_0LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17464_01 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_1RE---_1LB1RF_1RG1LG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_1LE---_1RB1LF_1LG1RG_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17464_02 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LF_1RE1LG_0RF1RD_1LB1RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RF_1LE1RG_0LF1LD_1RB1LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17464_03 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1RF_1RE1LB_1LA1RF_0RD0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD1LF_1LE1RB_1RA1LF_0LD0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17464_04 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_0RE1LD_1RF1LA_1LE0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_0LE1RD_1LF1RA_1RE0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_05 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0LG_1LA0LB_1RF0RE_1LA0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0RG_1RA0RB_1LF0LE_1RA0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_06 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LE_1LA0LG_1LA0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RE_1RA0RG_1RA0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_07 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LB_1LA0RF_1RE0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RB_1RA0LF_1LE0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17464_08 : ~halts (TM_from_str "1RB0LC_0LA0RG_0LD0RB_1RC0LE_1LF1LB_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LG_0RD0LB_1LC0RE_1RF1RB_1LG---_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17464_09 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD0LF_0RE1LB_1LA1RF_0RD0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RA_1RD0RF_0LE1RB_1RA1LF_0LD0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_10 : ~halts (TM_from_str "1RB0LC_0LA1RC_1LD1LE_1LA0LG_1LA0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LC_1RD1RE_1RA0RG_1RA0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_11 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_0RF0RF_1RD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_0LF0LF_1LD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_12 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_0RF0RF_1RD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_0LF0LF_1LD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17464_13 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA1LB_0LE0RF_1RD1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA1RB_0RE0LF_1LD1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17464_14 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0RD_1RE0RB_1LA0RD_1LG0LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1RF0LD_1LE0LB_1RA0LD_1RG0RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
