(* SBC7_18893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18893_00 : ~halts (TM_from_str "1RB0RC_0LC0LE_1LD0RB_1RD1RE_0RF1LG_1RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18893_01 : ~halts (TM_from_str "1RB0RC_0LC0LE_1LD0RB_1RD1RE_0RF1LG_1RA1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18893_02 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RB1LD_1RD1RE_0RF1LG_1RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18893_03 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RE1LD_1LB1RF_0RD1LG_0RD0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RE_1LE1RD_1RB1LF_0LD1RG_0LD0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18893_04 : ~halts (TM_from_str "1RB0RC_0LC0LF_0RE0LD_1LE0LG_1LF0RF_1LA1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_0LE0RD_1RE0RG_1RF0LF_1RA1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18893_05 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LD0RB_1RE1RF_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18893_06 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE1RF_1RA0RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18893_07 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0RD_0RE1RA_1LA---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18893_08 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0RD_1RE1RA_0LF---_0LG1LF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18893_09 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0RD_1RE1RA_0LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18893_10 : ~halts (TM_from_str "1RB0RC_0LC0LG_1LD0RB_1RE0LB_1RA1RF_0RE---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18893_11 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RD0RD_1RE1RA_1RF---_0LB1RA_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18893_12 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE0RD_1RC1RA_1LF1RA_---0LE_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18893_13 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE0RD_1RC1RA_1RF1RA_0LB---_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18893_14 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_0LB0RD_1RF---_0RA0LA_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.
