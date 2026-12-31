(* SBC7_15774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LF1RB_0LE1LG_0RC0LF_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RF1LB_0RE1RG_0LC0RF_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_01 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LF1RB_0LE1RE_0RC0LF_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RF1LB_0RE1LE_0LC0RF_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_02 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LF1RB_0LE1RG_0RC0LF_0LA---_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RF1LB_0RE1LG_0LC0RF_0RA---_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15774_03 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RF0LD_0RE1LB_1RC1RG_---0RA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RF1RA_0RF0LE_1LC0LG_0LC0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RF1RA_0RF0LE_1LC1LG_0LC0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15774_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RG1RB_1RE0RC_1LF0LE_1LA1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1LG1LB_1LE0LC_1RF0RE_1RA1RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LA1RD_1LE0RB_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_0RA1LD_1RE0LB_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15774_08 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RA1RD_1LA0LD_1RC1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15774_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA0RA_1RE1RC_0RG0LF_---0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15774_10 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA0RD_0RE0LE_1LF1RG_0LG---_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15774_11 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LB_1RF0LG_0RA0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RB_1LF0RG_0LA0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15774_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA1RA_0LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA1LA_0RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15774_13 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD1LB_1RB0LF_---0RA_0LG1LC_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD1RB_1LB0RF_---0LA_0RG1RC_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15774_14 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD1LB_1RB0LF_---0RA_1LG1LC_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD1RB_1LB0RF_---0LA_1RG1RC_0LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
