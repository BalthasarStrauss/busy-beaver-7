(* SBC7_19505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19505_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA0LD_1LA1RF_1RD0RE_0RC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19505_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LA_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RA_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19505_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LA_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RA_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19505_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19505_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19505_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LB_0RF1LE_1LB0LC_0RG0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RB_0LF1RE_1RB0RC_0LG0LE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19505_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_0LC0LE_0LG1LD_0RG---_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_0RC0RE_0RG1RD_0LG---_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19505_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19505_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LF_---1RE_1RB1LA_0LB0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RF_---1LE_1LB1RA_0RB0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19505_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LF_0LC0LE_0LG1LD_0RB---_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RF_0RC0RE_0RG1RD_0LB---_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19505_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LF_0LC0LE_0LG1LD_0RB---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RF_0RC0RE_0RG1RD_0LB---_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19505_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RB_0LD1LB_---1RF_0RG0LF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19505_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RB_0LF1LB_---1RF_0RG0LF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=1011 *)
Lemma sbc7_19505_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE1LD_1RB0LG_1RB0RA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE1RD_1LB0RG_1LB0LA_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B G D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19505_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LB_1LE0LD_1RB0LC_0RG---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RB_1RE0RD_1LB0RC_0LG---_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
