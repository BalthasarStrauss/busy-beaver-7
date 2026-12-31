(* SBC7_15515.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15515) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_00 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RF_0RE0LG_0LA1LE_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LF_0LE0RG_0RA1RE_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_01 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RF_0RE0LG_1LA1LF_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LF_0LE0RG_1RA1RF_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15515_02 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RF_1RE0LG_1LA1LF_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LF_1LE0RG_1RA1RF_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_03 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RG_0RE0LE_0LA1LF_0LA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LG_0LE0RE_0RA1RF_0RA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_04 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RG_0RE0LF_0LA1LF_0LA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LG_0LE0RF_0RA1RF_0RA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_05 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RG_0RE0LF_1LA1LF_0LA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LG_0LE0RF_1RA1RF_0RA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_06 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RG_0RE0LF_1LA1LF_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LG_0LE0RF_1RA1RF_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15515_07 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RG_0RE0LF_1LA1LF_0LA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LG_0LE0RF_1RA1RF_0RA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15515_08 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD1LE_0LA1RF_0RF---_1LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD1RE_0RA1LF_0LF---_1RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15515_09 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD1LE_0LA1RG_0RF---_1LA0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD1RE_0RA1LG_0LF---_1RA0LF_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15515_10 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD1RE_0LA1RF_0LF1LB_---0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD1LE_0RA1LF_0RF1RB_---0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15515_11 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD1RE_0LA1RF_1LF1LB_---0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD1LE_0RA1LF_1RF1RB_---0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15515_12 : ~halts (TM_from_str "1RB1LC_0RC0RC_1RD0LF_1RE0RA_1LA1LD_1LG1RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15515_13 : ~halts (TM_from_str "1RB1LC_0RC0RC_1RD0RF_1LE0LD_1LA1LD_1RG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1LD0LF_1RE0RD_1RA1RD_1LG1LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15515_14 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
