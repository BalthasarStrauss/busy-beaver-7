(* SBC7_13125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13125_00 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE0LF_1LB1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13125_01 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LB_1RE1RG_0RF0LA_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13125_02 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RC_1LG1LE_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LC_1RG1RE_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_13125_03 : ~halts (TM_from_str "1RB---_0LC0RE_0LF1RD_1LB1RF_1RB0RD_1RA0LG_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13125_04 : ~halts (TM_from_str "1RB---_0LC0RE_0LG1RD_1LB1RG_0RF0LE_0RD1LB_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13125_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RC0LE_0RF0LC_1LG1RA_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13125_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LG1RD_1LE0LB_0RF0RF_0RA1RC_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RG1LD_1RE0RB_0LF0LF_0LA1LC_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13125_07 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_0RB0LE_0RF1LC_1LC1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13125_08 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0RD_1LC0LA_0RF0LE_1LB1RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13125_09 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13125_10 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_1LE0LG_1RF0LA_1LD1RG_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13125_11 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RG_0RD1LF_0RF0LD_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13125_12 : ~halts (TM_from_str "1RB---_0LC0RF_0LD0RC_1LE0LA_1RB1LC_1RE1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RD0LC_1RE0RA_1LB1RC_1LE1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13125_13 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0RE1LB_1LF1RG_0RD0LF_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13125_14 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LD_1RE0LF_0LB1RC_1LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
