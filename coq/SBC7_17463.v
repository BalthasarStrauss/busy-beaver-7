(* SBC7_17463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17463_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LB1LG_1RB1RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RB1RG_1LB1LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17463_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE0LD_0RE1RC_1RF0LG_1RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE0RD_0LE1LC_1LF0RG_1LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17463_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_1LE---_1LF0RF_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_1RE---_1RF0LF_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17463_03 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LG1RD_1RG1LE_1LB1RA_0LD0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RG1LD_1LG1RE_1RB1LA_0RD0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17463_04 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RF0LD_0LE---_1LA0RC_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_0LF0RD_0RE---_1RA0LC_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17463_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RB0LD_1LE0LA_1LC0RF_0RA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_0LB0RD_1RE0RA_1RC0LF_0LA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17463_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1LE---_1LF0RF_0LC0RG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_1RE---_1RF0LF_0RC0LG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17463_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_1LC0LG_0LF1RE_---0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_1RC0RG_0RF1LE_---0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17463_08 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_0LB0RD_1LA1RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_0RB0LD_1RA1LG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17463_09 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RG_1LE0LD_1LF0LA_1LG1LC_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LG_1RE0RD_1RF0RA_1RG1RC_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17463_10 : ~halts (TM_from_str "1RB0LB_1RC0LF_0LD0LA_1LB0RE_1RD1LC_1LG---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RF_0RD0RA_1RB0LE_1LD1RC_1RG---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17463_11 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RD_0RG0LE_0LD1LF_1RC---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LD_0LG0RE_0RD1RF_1LC---_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17463_12 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0LA_1LE0RB_1LC0RB_0LG---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0RA_1RE0LB_1RC0LB_0RG---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17463_13 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0LA_1LE0RB_1LC1LC_0LG---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0RA_1RE0LB_1RC1RC_0RG---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17463_14 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LF_1LE0LB_1RF0LC_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RF_1RE0RB_1LF0RC_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
