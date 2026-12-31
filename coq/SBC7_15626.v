(* SBC7_15626.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15626) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_00 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15626_01 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15626_02 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD0LB_1RE0RD_1RF1RD_0RA0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D G [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_15626_03 : ~halts (TM_from_str "1RB1LC_1LC0LC_0RF1LD_1LE---_1LB0RG_0RA1RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15626_04 : ~halts (TM_from_str "1RB1LC_1LC0LD_0RD0RC_1RE0LF_1LD1RA_0LG0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RD_0LD0LC_1LE0RF_1RD1LA_0RG0RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15626_05 : ~halts (TM_from_str "1RB1LC_1LC0LD_1RE0RB_0LC0RE_0RF0LE_1RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_06 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RF0RE_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_07 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RE0LA_1RB0RF_1RG---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_08 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0RA_1LE1RC_---0LF_1LB1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0LA_1RE1LC_---0RF_1RB1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_09 : ~halts (TM_from_str "1RB1LC_1LC0LF_---0LD_1RE0LE_1RB1LF_1RA0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15626_10 : ~halts (TM_from_str "1RB1LC_1LC0LF_0LB1RD_---0RE_0RC1RA_1RG0LE_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_11 : ~halts (TM_from_str "1RB1LC_1LC0LF_0LD0RA_1RE0LA_1RB---_1RG0RF_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_12 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RA0LD_0RE0LA_0LC0RF_1RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15626_13 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RA0LD_0RE0LA_0LC0RG_1RD0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15626_14 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD0LB_1RE1RE_0RA0LA_0LG0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.
