(* SBC7_13144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13144_00 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LC_1LE1RG_1LF0RC_1RB1RC_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13144_01 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LD_0RE0LD_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_13144_02 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_0RC1LG_1LF1RD_0LA0LB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE0RD_0LC1RG_1RF1LD_0RA0RB_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D B [0] [0] [1;0;0] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_13144_03 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_0LA1RE_0RC1RG_0LG1LC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF0LD_0RA1LE_0LC1LG_0RG1RC_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13144_04 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_0LG1RE_0RC0LB_0LG0LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF0LD_0RG1LE_0LC0RB_0RG0RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13144_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RB0LD_0LE1RG_1RD1LB_0LG0RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LB0RD_0RE1LG_1LD1RB_0RG0LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13144_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1RA_0LB1RA_0RG0RF_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13144_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0RE1RF_0LB0RA_0RG1RF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13144_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC1RF_1LF0RA_0RG1RF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13144_09 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13144_10 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB1LA_0LE0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB1RA_0RE0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13144_11 : ~halts (TM_from_str "1RB---_1LC0LG_0LE0RD_1RF0LC_0RD1LA_1LE1RG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RE0LD_1LF0RC_0LD1RA_1RE1LG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13144_12 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_1RE0LC_0RA1RF_1RG1RB_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13144_13 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1LG0LE_0RF1RG_1RC0LA_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RF0LD_1RG0RE_0LF1LG_1LC0RA_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13144_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RB1LD_1LE0LC_1LF0RB_1RE1LA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB1RD_1RE0RC_1RF0LB_1LE1RA_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
