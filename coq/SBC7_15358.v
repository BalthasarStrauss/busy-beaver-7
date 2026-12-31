(* SBC7_15358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15358_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RA0LD_1RE1LF_0RC0LB_0RE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15358_01 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0RA_1RF1RE_0RG0RD_0LA---_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15358_02 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0RA_1RF1RE_0RG0RD_0LA---_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15358_03 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RE0LD_1LB0RC_0RA1RD_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1LE0RD_1RB0LC_0LA1LD_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15358_04 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RE0LD_1LB0RC_0RA1RD_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1LE0RD_1RB0LC_0LA1LD_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15358_05 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LA1LD_1RE1LF_1LA0RD_0RC0LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RA1RD_1LE1RF_1RA0LD_0LC0RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15358_06 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LA1LD_1RE1LF_1LA0RD_1RE0LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RA1RD_1LE1RF_1RA0LD_1LE0RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15358_07 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15358_08 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF0RD_0RE1RD_1LE1LB_0RA---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF0LD_0LE1LD_1RE1RB_0LA---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15358_09 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF1RD_---0RE_0RB0LC_0LA0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF1LD_---0LE_0LB0RC_0RA0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15358_10 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF1RD_---0RE_0RB0LG_0LA0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF1LD_---0LE_0LB0RG_0RA0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15358_11 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF1RD_---0RE_0RB1LA_0LA0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF1LD_---0LE_0LB1RA_0RA0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15358_12 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF1RD_---0RE_0RB1LE_0LA0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF1LD_---0LE_0LB1RE_0RA0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15358_13 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF1RD_---0RE_0RB1RB_0LA0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF1LD_---0LE_0LB1LB_0RA0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15358_14 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF1RD_---0RE_1LB0RB_0LA0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF1LD_---0LE_1RB0LB_0RA0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
