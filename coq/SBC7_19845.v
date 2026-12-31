(* SBC7_19845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19845_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LD_0RE1LB_1LB0RB_0LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RD_0LE1RB_1RB0LB_0RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19845_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RD0LD_0RE1RG_1LF1RC_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19845_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_---0RD_1LA0LA_0RF1RE_1LD1LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_---0LD_1RA0RA_0LF1LE_1RD1RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19845_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1LE_1LB0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1RE_1RB0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19845_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1LE_1LD0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1RE_1RD0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19845_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1RA_1LD0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1LA_1RD0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19845_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1RB_1LB1RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1LB_1RB1LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19845_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1LA_1RF1RG_1RC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19845_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1LA_1RC0RG_0RF0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19845_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1LA_1RC1RG_0RF0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19845_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB1LA_1RC1RG_0RF0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19845_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD0RB_0RD1RE_1RF1RG_1LA0LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19845_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_0RD1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_0LD1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19845_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_0RD1LA_1RC1RE_0RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_0LD1RA_1LC1LE_0LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19845_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_0RE1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_0LE1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
