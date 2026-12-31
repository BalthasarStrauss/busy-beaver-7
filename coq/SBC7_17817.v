(* SBC7_17817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17817_00 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_0LE---_1LG1LF_1LB1LG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_0RE---_1RG1RF_1RB1RG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17817_01 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1LE---_1RC1LF_1LB0LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1RE---_1LC1RF_1RB0RA_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17817_02 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1LE1LA_1RA1LF_1LB1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1RE1RA_1LA1RF_1RB1LD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17817_03 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LD1RG_1LE0LD_1RA1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RD1LG_1RE0RD_1LA1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17817_04 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0RF_0LE0LG_1LB1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0LF_0RE0RG_1RB1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_17817_05 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RA_1LE1RG_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD0LA_1RE1LG_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A F D [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17817_06 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE---_0LF1LE_0LG0LD_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0LA_1RE---_0RF1RE_0RG0RD_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17817_07 : ~halts (TM_from_str "1RB0LA_1LC0LB_1RE0LD_1LB1RF_0LA0RD_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RB_1LE0RD_1RB1LF_0RA0LD_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17817_08 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RF_1RB0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LF_1LB0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17817_09 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RG_1LF0LG_1LG1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LG_1RF0RG_1RG1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17817_10 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE1LG_1RB0LF_0LC0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE1RG_1LB0RF_0RC0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17817_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_1LE0RF_1RB0LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_1RE0LF_1LB0RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17817_12 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RE0LD_1LE1LG_0LB0LF_0LC1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_1LE0RD_1RE1RG_0RB0RF_0RC1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17817_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LD0LC_1LE0RF_1RB0LG_0RA0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RD0RC_1RE0LF_1LB0RG_0LA0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17817_14 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA1LF_1RG1RF_0RA0LB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA1RF_1LG1LF_0LA0RB_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.
