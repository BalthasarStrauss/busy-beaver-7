(* SBC7_17363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17363_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_1LE1LD_1RB0LG_0RA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD---_1RE1RD_1LB0RG_0LA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17363_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_1LE0RA_1LA1LE_---1RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_1RE0LA_1RA1RE_---1LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17363_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0RD_1RC1LB_1LF---_1LC0LG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA0LD_1LC1RB_1RF---_1RC0RG_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17363_03 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF1LG_1LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF1RG_1RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17363_04 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA---_1LF0RA_0LA1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA---_1RF0LA_0RA1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17363_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_1RE---_1LD1LF_1LB0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LG_1LE---_1RD1RF_1RB0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G B F [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17363_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_1LE0RG_0RC1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LA_1RE0LG_0LC1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17363_07 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0LA_0LB1LC_0RD1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LF_0RA0RA_0RB1RC_0LD1RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17363_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0LB_1RC0RA_0LG0RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0RB_1LC0LA_0RG0LD_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17363_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0LB_1RC0RA_0LG1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0RB_1LC0LA_0RG1RB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17363_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RA_1LA0RC_1LB1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LA_1RA0LC_1RB1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17363_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LA_1LA1LG_0LD0LF_1LE1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RA_1RA1RG_0RD0RF_1RE1LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17363_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD0LG_0LA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD0RG_0RA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17363_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RF_0LA0LG_1RA1LC_1RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LF_0RA0RG_1LA1RC_1LB1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17363_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD1LD_0LA1RB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD1RD_0RA1LB_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
