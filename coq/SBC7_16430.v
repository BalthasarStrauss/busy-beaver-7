(* SBC7_16430.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16430) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16430_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA0LD_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16430_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA0RB_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16430_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1RB_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16430_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE1LA_0LA0RC_0LF0RA_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE1RA_0RA0LC_0RF0LA_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16430_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF0LD_1RA0LE_1LC1RB_---0LG_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16430_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF0LD_1RA0LE_1LC1RE_---0LG_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16430_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF1LD_1LE0RA_1LF0LG_1RB0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LF1RD_1RE0LA_1RF0RG_1LB0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16430_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RG0LD_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16430_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RG0RB_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16430_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RG1RB_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16430_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RA0RE_1RD1RG_1RA0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16430_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1LD1LE_1RF---_0LG0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1RD1RE_1LF---_0RG0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_16430_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1RE---_0RG1LF_0LC0RF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1LE---_0LG1RF_0RC0LF_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_16430_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1RE---_0RG1RF_0LC0RF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1LE---_0LG1LF_0RC0LF_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16430_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1LD_0LB1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1RD_0RB1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
