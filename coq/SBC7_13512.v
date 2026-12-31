(* SBC7_13512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_00 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA0RA_0LF0RC_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA0LA_0RF0LC_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_01 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA0RA_0LG0RF_---1RE_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA0LA_0RG0LF_---1LE_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_02 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA1LF_0LD0RC_0RG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA1RF_0RD0LC_0LG---_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_03 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA1LG_0LD0RF_---1RE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA1RG_0RD0LF_---1LE_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_04 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA1LG_0LF0RC_---0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA1RG_0RF0LC_---0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_05 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA1LG_0LF0RC_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA1RG_0RF0LC_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13512_06 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD1RE_1LA1LG_0LG0RF_---1RE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD1LE_1RA1RG_0RG0LF_---1LE_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13512_07 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RD1LA_1LE---_1LF1RG_1RE0RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13512_08 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RD1LA_1LE---_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13512_09 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RE1LD_---0LC_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13512_10 : ~halts (TM_from_str "1RB0LC_1LC---_0LA0LD_1RE1LG_0RF1LE_0RB0RG_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RA0RD_1LE1RG_0LF1RE_0LB0LG_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A F [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13512_11 : ~halts (TM_from_str "1RB0LC_1LC---_0LD0LB_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RD0RB_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13512_12 : ~halts (TM_from_str "1RB0LC_1LC---_0LE0RD_1LG1LB_0LF0LB_0LD1RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RE0LD_1RG1RB_0RF0RB_0RD1LG_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13512_13 : ~halts (TM_from_str "1RB0LC_1LC---_0LE1RD_1LE0RD_0RF1LG_1RD1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RE1LD_1RE0LD_0LF1RG_1LD1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13512_14 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_0RE1LF_1LC1RG_0LG1RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
