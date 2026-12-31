(* SBC7_13500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13500_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LF_1RE---_0RC0RF_0LG1RB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13500_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA0RB_---1LF_1LG0LB_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13500_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA0RB_---1LF_1LG1RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13500_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB---_1RG1LF_0RA0RF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB---_1LG1RF_0LA0LF_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13500_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB---_1RG1LF_0RA0RF_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB---_1LG1RF_0LA0LF_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13500_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB0LA_1RD1LF_0RG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB0RA_1LD1RF_0LG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13500_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB0LG_1RD1LF_0RA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB0RG_1LD1RF_0LA0LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13500_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LG_0LB0LB_0RF1LD_1LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RG_0RB0RB_0LF1RD_1RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13500_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LG_0RD0LB_0RF1LD_1LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RG_0LD0RB_0LF1RD_1RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13500_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LG_0RE0LB_0RF1LD_1LB1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RG_0LE0RB_0LF1RD_1RB1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13500_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LG_0RE0LB_0RF1LD_1LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RG_0LE0RB_0LF1RD_1RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13500_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LG_1RC0LB_0RF1LD_1LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RG_1LC0RB_0LF1RD_1RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13500_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LA_1LB0LG_0RD1LF_0RA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RA_1RB0RG_0LD1RF_0LA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13500_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RD_0RC0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13500_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RD_1RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
