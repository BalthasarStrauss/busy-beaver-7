(* SBC7_14007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14007_00 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1LG_1LF---_1LG0LC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1RG_1RF---_1RG0RC_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14007_01 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1LG_1LF---_1LG0LC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1RG_1RF---_1RG0RC_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14007_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1LC0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1RC0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14007_03 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LE1RD_1LA1RB_1LF---_1RG0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RE1LD_1RA1LB_1RF---_1LG0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14007_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RF0LD_1LE0RC_1RB0LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14007_05 : ~halts (TM_from_str "1RB0LE_1LB1LC_0LD0LA_1LE0RF_1LF1LC_0RG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_0RD0RA_1RE0LF_1RF1RC_0LG---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14007_06 : ~halts (TM_from_str "1RB0LE_1LB1LC_0LD1RG_0RE---_1LF0RA_1LA1LD_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_0RD1LG_0LE---_1RF0LA_1RA1RD_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14007_07 : ~halts (TM_from_str "1RB0LE_1LB1LC_0LD1RG_0RE---_1LF0RA_1LA1LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_0RD1LG_0LE---_1RF0LA_1RA1RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14007_08 : ~halts (TM_from_str "1RB0LE_1LB1LC_1LA1RD_---0RE_1LG1RF_0LF0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_1RA1LD_---0LE_1RG1LF_0RF0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14007_09 : ~halts (TM_from_str "1RB0LE_1LB1LC_1LD0RD_0RA1LE_1RC0LF_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_1RD0LD_0LA1RE_1LC0RF_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14007_10 : ~halts (TM_from_str "1RB0LE_1LB1LC_1LD1LF_0LE0RF_1RF1RA_0RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_1RD1RF_0RE0LF_1LF1LA_0LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14007_11 : ~halts (TM_from_str "1RB0LE_1LB1LC_1LD1RC_0LE0RA_1LF0LG_1LA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_1RD1LC_0RE0LA_1RF0RG_1RA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14007_12 : ~halts (TM_from_str "1RB0LE_1LB1RC_---1LD_1RF1LA_1LD1RG_1RE0RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_14007_13 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RD0RB_1LE0RB_0LF1LG_1RC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_0LD0LB_1RE0LB_0RF1RG_1LC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14007_14 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LD1RD_1LA0RF_---0RA_0LB1LG_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1RD1LD_1RA0LF_---0LA_0RB1RG_0RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
