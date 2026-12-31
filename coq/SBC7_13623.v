(* SBC7_13623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13623_00 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA1RD_0RE0LF_1LF0RC_0LA---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13623_01 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LC1RD_1LE0LF_0RD1LE_1LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RC1LD_1RE0RF_0LD1RE_1RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13623_02 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LD0RC_0LE---_0RF1LG_1LA0RD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RD0LC_0RE---_0LF1RG_1RA0LD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13623_03 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LD0RC_0LE---_0RF1LG_1LA0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RD0LC_0RE---_0LF1RG_1RA0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13623_04 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE0RD_1LB0LB_1RF1RB_---1RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13623_05 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE1RD_0RB0LB_0LA1RF_0RC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13623_06 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE1RD_0RB0LC_0LA1RF_0RC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13623_07 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE1RD_0RB0LD_0LA1RF_0RC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13623_08 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE1RD_0RB0RG_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RE1LD_0LB0LG_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_13623_09 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE1RD_0RB1RE_0LA1RF_0RC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13623_10 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13623_11 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13623_12 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF1RD_1RE0RB_0RC1LB_0LD1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13623_13 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RB1RD_0RE0LG_1LF1RC_0LA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13623_14 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
