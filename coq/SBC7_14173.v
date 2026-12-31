(* SBC7_14173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14173_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14173_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_0LE1LA_1LA1LC_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_0RE1RA_1RA1RC_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14173_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_0LE1RG_1LA1LC_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_0RE1LG_1RA1RC_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14173_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_0RE1LA_0LF1RF_1LG0RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14173_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LE_0LE1RA_0RA1LE_1LC0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LB1RA_0LC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LB1RA_0LC1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LB1RA_0LG---_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LB1RG_0LC0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LF1RA_0LC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LF1RA_0LC1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LF1RA_0LG---_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14173_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LF_0RE0LA_1LF1RG_0LC0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14173_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1RE_0LE1RA_0RA1LE_1LC1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14173_14 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LC0LD_1LA0RF_1RD---_0RG1RB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
