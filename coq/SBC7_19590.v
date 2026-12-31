(* SBC7_19590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_00 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1RB_0RF1LE_0LA---_1RG0LC_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD1LB_0LF1RE_0RA---_1LG0RC_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_01 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1RB_0RF1LE_0LA---_1RG0LC_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD1LB_0LF1RE_0RA---_1LG0RC_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_02 : ~halts (TM_from_str "1RB1LD_1LC0RC_0LE0LD_0RE0LG_1RF1LB_0RB1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_0RE0RD_0LE0RG_1LF1RB_0LB1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19590_03 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RE0LD_1LB0LG_1RF1LE_1LA0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_0LE0RD_1RB0RG_1LF1RE_1RA0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19590_04 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RF1RA_1RE0LE_1LA1LC_---1RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_05 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB0RA_0LE0RG_1LF0RA_1LC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB0LA_0RE0LG_1RF0LA_1RC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_06 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF0LD_1RE0LD_0LA0RC_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_07 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF0LD_1RE0LD_0LA0RF_1RB1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19590_08 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA0RA_1LE1LG_1RF1LC_0LC0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA0LA_1RE1RG_1LF1RC_0RC0LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_09 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_1LE0RC_0LA0LF_0RF0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_1RE0LC_0RA0RF_0LF0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19590_10 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_1LE0RC_0LA0RF_---0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_1RE0LC_0RA0LF_---0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_1LE0RC_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_1RE0LC_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19590_12 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_1LE0RC_0LA0RF_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_1RE0LC_0RA0LF_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19590_13 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LF1RB_1LE0RC_0LA1RG_1RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RF1LB_1RE0LC_0RA1LG_1LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_19590_14 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA0LD_1LE0RF_1LA0LG_1RD0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA0RD_1RE0LF_1RA0RG_1LD0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.
