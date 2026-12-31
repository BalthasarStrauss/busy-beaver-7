(* SBC7_17789.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17789) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17789_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1LA_0LG0LF_---0LG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1RA_0RG0RF_---0RG_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17789_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LC1LA_0RC1LA_1LD1LF_0LG0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RC1RA_0LC1RA_1RD1RF_0RG0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17789_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RD_0LC0LF_1LG---_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LD_0RC0RF_1RG---_1LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17789_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RE_0LC1LF_1LG---_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LE_0RC1RF_1RG---_0LG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17789_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC1LA_0RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC1RA_0LG---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_17789_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LB_0LE0LF_1RD0RA_1LG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RB_0RE0RF_1LD0LA_1RG1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [1] [0;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17789_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG0LB_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG0RB_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17789_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17789_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_0LB1RE_0LC0RG_1LE0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0LD_0RB1LE_0RC0LG_1RE0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17789_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0RD_0LF1LE_0LB---_0RA0RG_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0LD_0RF1RE_0RB---_0LA0LG_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17789_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RE0LD_0LC0LG_1LF1RB_0RE0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LE0RD_0RC0RG_1RF1LB_0LE0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17789_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0RD_0LA0RB_1LF---_1RC0LD_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0LD_0RA0LB_1RF---_1LC0RD_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17789_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1RD_1LA1LA_1LF0LD_0LB---_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1LD_1RA1RA_1RF0RD_0RB---_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G A D [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17789_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE0LD_1LC---_1LF0LA_0LG0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE0RD_1RC---_1RF0RA_0RG0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17789_14 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_0LC1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_0RC1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
