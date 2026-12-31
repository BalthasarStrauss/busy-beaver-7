(* SBC7_14026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14026_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LB_0RB---_0LF1RA_1LG0RE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RB_0LB---_0RF1LA_1RG0LE_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14026_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LB_0RB---_0LF1RA_1LG1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RB_0LB---_0RF1LA_1RG1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14026_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG0LD_1RD1LA_0RB1LF_0RD0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG0RD_1LD1RA_0LB1RF_0LD0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14026_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG0LD_1RD1LA_0RB1LF_1RB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG0RD_1LD1RA_0LB1RF_1LB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14026_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG1LD_1RA0RC_0RB1LF_1RB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG1RD_1LA0LC_0LB1RF_1LB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14026_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG1LD_1RA1RA_0RB1LF_1RB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG1RD_1LA1LA_0LB1RF_1LB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14026_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG1LD_1RC1RA_0RB1LF_1RB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG1RD_1LC1LA_0LB1RF_1LB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14026_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF0RG_0LB0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14026_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF1RG_0LB0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14026_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF1RG_0LB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14026_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD1LB_---0LB_1LF0RG_1LA0RD_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD1RB_---0RB_1RF0LG_1RA0LD_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_14026_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB0RD_1LG1RF_0RG---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14026_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0RB0LA_0RG0LF_---1RE_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14026_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_1LA1RF_1LD0RF_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LE0RD_1RA1LF_1RD0LF_1LB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14026_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1LA0RA_0LC1LF_1LG---_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA0LA_0RC1RF_1RG---_0LG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
