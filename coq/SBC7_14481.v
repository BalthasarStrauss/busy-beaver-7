(* SBC7_14481.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14481) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14481_00 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_1RB1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_1LB1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14481_01 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_1RG1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_1LG1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14481_02 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RB_1LE1LE_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LB_1RE1RE_0RA1RF_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14481_03 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0LA_1RE---_1LF0LF_1LG1LE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LC_0RD0RA_1LE---_1RF0RF_1RG1RE_1RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14481_04 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0RE_1LE1RF_1RA1LC_0RG---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14481_05 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0RE_1RE0LE_1RF1LG_1LC0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14481_06 : ~halts (TM_from_str "1RB0RA_0RC1RC_0RD0RG_0LE---_1LF1LE_1LG0RC_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14481_07 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0LA_1LE---_1LF0LF_1LG1LE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LC_1RD0RA_1RE---_1RF0RF_1RG1RE_1RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14481_08 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD0RG_1LE0RF_1RA0RF_1LC0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0RD0LG_1RE0LF_1LA0LF_1RC0RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14481_09 : ~halts (TM_from_str "1RB0RA_0RC1RD_0RD---_0LE0RD_1LF0LE_1LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0LD---_0RE0LD_1RF0RE_1RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14481_10 : ~halts (TM_from_str "1RB0RA_0RC1RD_0RD---_0LE0RD_1LF0LE_1LG0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0LD---_0RE0LD_1RF0RE_1RG0LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14481_11 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD---_0RE0RA_0RF0LF_1LG1RG_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14481_12 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD---_0RE0RG_1RG0LF_1LG1RD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010011 d1=010111 d1a=01 *)
Lemma sbc7_14481_13 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD1LG_1LE1LA_0LF0RF_1RA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD1RG_1RE1RA_0RF0LF_1LA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D C [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_14481_14 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LC0LD_1RE1RG_0LF1LA_1LD1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LE_1RC0RD_1LE1LG_0RF1RA_1RD1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.
