(* SBC7_13475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=11 *)
Lemma sbc7_13475_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_1RE0RG_1RA0RE_0RG---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13475_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_0RE0LG_1LB1RF_1LD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_0LE0RG_1RB1LF_1RD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13475_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_0RE0RG_0LB0LA_1RD---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_0LE0LG_0RB0RA_1LD---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13475_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_0RE0RG_0LB0LF_1RD---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_0LE0LG_0RB0RF_1LD---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13475_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13475_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13475_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RD_1RE0RB_1LF0LE_1LG1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LD_1LE0LB_1RF0RE_1RG1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13475_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_0LE0RD_0RB---_1RA0RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13475_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_0LE0RG_0RB---_1RA0RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13475_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE0LA_1RA1RG_1LD0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13475_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE1LD_1RA0LA_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13475_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE1LG_1RA0RA_1LD0RC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13475_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RC_1LE1LB_0LB---_0LA1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LC_1RE1RB_0RB---_0RA1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A D [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13475_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RE_0RE0LG_1LB1RF_1LD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LE_0LE0RG_1RB1LF_1RD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13475_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RG_1LE0LB_1LB---_1RG1LA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LG_1RE0RB_1RB---_1LG1RA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
