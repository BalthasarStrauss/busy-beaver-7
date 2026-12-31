(* SBC7_19549.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19549) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19549_00 : ~halts (TM_from_str "1RB1LD_0LC---_0RE0LD_0LE0LC_1RF1LG_0RG1RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0LE0RD_0RE0RC_1LF1RG_0LG1LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19549_01 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0RD_0LE0LG_1RF1LC_0RC1RA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_1RD0LD_0RE0RG_1LF1RC_0LC1LA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19549_02 : ~halts (TM_from_str "1RB1LD_0LC---_1RG0RD_0LE1RG_1RD0LF_1LE1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19549_03 : ~halts (TM_from_str "1RB1LD_0LC0LD_---0RD_1RE0RG_1LF1RA_0LG0LF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RD_---0LD_1LE0LG_1RF1LA_0RG0RF_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19549_04 : ~halts (TM_from_str "1RB1LD_0LC0LD_1LD0RC_0LE0RF_1RA0LA_1RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19549_05 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1RC_1LE0RF_0LA1RG_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1LC_1RE0LF_0RA1LG_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19549_06 : ~halts (TM_from_str "1RB1LD_0LC0LF_1LE0RD_1RC1LD_0RA1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_1RE0LD_1LC1RD_0LA1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19549_07 : ~halts (TM_from_str "1RB1LD_0LC0LF_1LE0RD_1RC1LE_0RA1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_1RE0LD_1LC1RE_0LA1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19549_08 : ~halts (TM_from_str "1RB1LD_0LC0LF_1LE0RD_1RC1LE_0RA1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_1RE0LD_1LC1RE_0LA1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19549_09 : ~halts (TM_from_str "1RB1LD_0LC0LF_1RE1LD_1LB0RB_0RD0LF_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_1LE1RD_1RB0LB_0LD0RF_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19549_10 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RG0LD_1LE1LB_0RF1RA_0LD1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LG0RD_1RE1RB_0LF1LA_0RD1LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19549_11 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0RE0RB_1RF0LB_1LE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19549_12 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0RE0RB_1RF0LB_1RG0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19549_13 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RC_0LA0LF_0RF0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LC_0RA0RF_0LF0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19549_14 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RC_0LA0RF_---0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LC_0RA0LF_---0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
