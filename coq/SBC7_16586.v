(* SBC7_16586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16586_00 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1LE_1LC---_0LF0LG_1LA0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1RE_1RC---_0RF0RG_1RA0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16586_01 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0RG_1RE1LG_1RF---_0LF0LD_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16586_02 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0RG_1RE1LG_1RF---_0LG0LD_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16586_03 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0RG_1RE1LG_1RF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16586_04 : ~halts (TM_from_str "1RB1RA_0RC0LB_1LD1RF_1LE0RG_0RF1RB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16586_05 : ~halts (TM_from_str "1RB1RA_0RC0LC_0RD0LG_1LD1LE_0LF0LB_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RC_0LD0RG_1RD1RE_0RF0RB_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16586_06 : ~halts (TM_from_str "1RB1RA_0RC0LC_0RD1RB_1LD1LE_0LF0LG_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RC_0LD1LB_1RD1RE_0RF0RG_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16586_07 : ~halts (TM_from_str "1RB1RA_0RC0LC_0RD1RB_1LD1LE_0LF0LG_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RC_0LD1LB_1RD1RE_0RF0RG_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16586_08 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0RE_1LE1RB_1LG0LF_1LD0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16586_09 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0RF_0LE0RG_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0LF_0RE0LG_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16586_10 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LG_0LE0RA_0RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RG_0RE0LA_0LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_16586_11 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD0RG_1LE1LF_0LB1LD_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD0LG_1RE1RF_0RB1RD_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16586_12 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD1RG_1LB---_0RF1LB_1LG0RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16586_13 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1LA_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1RA_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16586_14 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1LA_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1RA_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
