(* SBC7_19927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19927_00 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB0RD_1LE0RC_0LA0LE_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB0LD_1RE0LC_0RA0RE_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19927_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD---_1RE0RD_1LA1RG_1RA0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19927_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LD_0RE1RG_1LF1RC_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19927_03 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD0LF_1LA0RE_1RD1LA_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD0RF_1RA0LE_1LD1RA_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19927_04 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD0LF_1LA0RE_1RD1LA_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD0RF_1RA0LE_1LD1RA_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19927_05 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD0LF_1LA0RE_1RD1LE_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD0RF_1RA0LE_1LD1RE_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19927_06 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD0LF_1LA0RE_1RD1LE_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD0RF_1RA0LE_1LD1RE_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19927_07 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0LF_0LE1RA_1LF0RG_1LC0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0RF_0RE1LA_1RF0LG_1RC0RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19927_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0LF_0LE1RA_1LF1RG_1LC0LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0RF_0RE1LA_1RF1LG_1RC0RB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19927_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0LG_1LA1LA_1LF0RG_1LD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0RG_1RA1RA_1RF0LG_1RD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19927_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1RC_1LA1LA_1LF0RG_1LD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1LC_1RA1RA_1RF0LG_1RD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19927_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC1LD_1LA1LD_0RE1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC1RD_1RA1RD_0LE1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19927_12 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC1LD_1LA1LD_0RE1RB_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC1RD_1RA1RD_0LE1LB_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19927_13 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC1RD_1LA1LD_0RE1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC1LD_1RA1RD_0LE1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19927_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RA_0LF0LE_1LG0LC_1RF0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
