(* SBC7_12711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12711_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LA0RA_---1RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RA0LA_---1LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12711_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LA0RF_1RB1RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RA0LF_1LB1LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0LD_1LA1LF_1LG0RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0RD_1RA1RF_1RG0LA_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12711_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LF_0RE0LB_1LB1RA_0LC1RG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12711_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0LD1LE_1LF0LA_0RC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0RD1RE_1RF0RA_0LC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_12711_05 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0RD_1LE1RF_1LB0LF_0RG0LB_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD0LD_1RE1LF_1RB0RF_0LG0RB_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_06 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1LA_1RE1LF_0RF0LB_1LC0RC_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1RA_1LE1RF_0LF0RB_1RC0LC_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_07 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RE_1RE1LF_0RF1LG_1LC1LA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LE_1LE1RF_0LF1RG_1RC1RA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE0RG_1RC1LF_0LB0RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE0LG_1LC1RF_0RB0LC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1LA_1RB1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1RA_1LB1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1LB_1RB1LF_0LB1LA_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB1RA_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1RF_0RF1LC_0LA1LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE1LF_0LF1RC_0RA1RB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12711_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE0RB_0RF1LC_0LA0RF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE0LB_0LF1RC_0RA0LF_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12711_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RE_1RE0LE_1RA1RF_1LD0RB_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12711_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LC_0LE1RF_1RG1LF_0LG1RF_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
