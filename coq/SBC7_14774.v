(* SBC7_14774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14774_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_1LE---_1RF0RF_1RB1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14774_01 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_1LE---_1RF0RF_1RG1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14774_02 : ~halts (TM_from_str "1RB0RD_1LC1RC_0LE1LA_---1LC_0RG1LF_0LG0RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0RE1RA_---1RC_0LG1RF_0RG0LF_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=11001 d1=01001 d1a=- *)
Lemma sbc7_14774_03 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RA0LD_0LE1LC_1RC1LF_1LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LA0RD_0RE1RC_1LC1RF_1RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;1;0;0;1] [0;1;0;0;1] [1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14774_04 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA0LE_0LF---_1RC0LG_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14774_05 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA0LE_1LF---_1RA0LG_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14774_06 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA0LE_1LF---_1RC0LG_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14774_07 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LA1LD_1LE1RB_0LC0LF_1LG0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RA1RD_1RE1LB_0RC0RF_1RG0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_14774_08 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_0RE0LG_1RF1LE_---0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_0LE0RG_1LF1RE_---0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14774_09 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LA0RA_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RA0LA_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14774_10 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LA0RA_1LG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RA0LA_1RG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14774_11 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LF0RA_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RF0LA_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_14774_12 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_1RG0RA_0LB0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_1LG0LA_0RB0LD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14774_13 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RD1LC_0RF1LE_1RF0LC_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14774_14 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD1RA_1RE0LF_0RB0RG_0RB1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
