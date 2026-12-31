(* SBC7_16288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16288_00 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LA1RD_---0RE_0LF0RG_1LA0LC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_1RA1LD_---0LE_0RF0LG_1RA0RC_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16288_01 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LE0LD_0LC---_1RF1LF_0LG0RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_1RE0RD_0RC---_1LF1RF_0RG0LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16288_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LA1RD_---0RE_0LF1RG_0RB0LC_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0RA1LD_---0LE_0RF1LG_0LB0RC_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16288_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_0LE0RG_1RF0LB_1RC---_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_0RE0LG_1LF0RB_1LC---_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16288_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LE1RF_0LB0LG_---0RB_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RE1LF_0RB0RG_---0LB_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16288_05 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0LA0RB_0LF0LG_1LD1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0RA0LB_0RF0RG_1RD1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16288_06 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_1LG0RB_0LA0LF_1LD0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_1RG0LB_0RA0RF_1RD0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16288_07 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RA0RD_---0RB_0LG0LF_1RG0LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1LA0LD_---0LB_0RG0RF_1LG0RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16288_08 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RG0LD_1LE1RF_1RD0LG_0RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1LG0RD_1RE1LF_1LD0RG_0LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16288_09 : ~halts (TM_from_str "1RB1LE_1LC1RC_0RA0RD_---0RB_0RF0LG_1LF1RE_1RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16288_10 : ~halts (TM_from_str "1RB1LE_1LC1RC_0RA0RD_---0RB_0RF0LG_1LG1RE_1RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_16288_11 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LA1RD_0LB0RC_1LG0LF_---0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LC_1RA1LD_0RB0LC_1RG0RF_---0RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D E A [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16288_12 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD0LB_0LF0LA_1RC0LB_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16288_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1RD_---0RE_0LF1RG_0RB0LC_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1LD_---0LE_0RF1LG_0LB0RC_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16288_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RA1RD_0RE0LA_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
