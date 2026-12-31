(* SBC7_14243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14243_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1LE0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14243_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LD1LE_---0LA_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RD1RE_---0RA_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14243_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LD1LE_---0LA_1LA1LG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RD1RE_---0RA_1RA1RG_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14243_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LD1LE_---1RF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RD1RE_---1LF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14243_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RD_0RB0LE_1LA0LF_1LA1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14243_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_1RC1LE_0LA1RA_0LD0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LE0RD_1LC1RE_0RA1LA_0RD0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14243_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE0RD_1LA0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14243_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE0RD_1LE0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_14243_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE1RD_0RC0RB_0LA1LE_1LC0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14243_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RG0LD_0LE---_1LF0LC_1RB0RG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LG0RD_0RE---_1RF0RC_1LB0LG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_14243_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RG0LD_1LE1LC_1RA1LA_---1RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14243_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0LD_1LE---_1LF1LF_1LC0RA_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0RD_1RE---_1RF1RF_1RC0LA_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14243_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0RD_0RF1LE_1RC1LA_1LB0LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0LD_0LF1RE_1LC1RA_1RB0RE_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14243_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA1RD_1LB0LE_0LA1RC_1LD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA1LD_1RB0RE_0RA1LC_1RD---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14243_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE0LD_0LC---_1LF0LA_0RA0RB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RE0RD_0RC---_1RF0RA_0LA0LB_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
