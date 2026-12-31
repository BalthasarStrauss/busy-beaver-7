(* SBC7_19550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_00 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RC_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LC_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19550_01 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RC_0LA0RF_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LC_0RA0LF_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19550_02 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RC_0LA1RF_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LC_0RA1LF_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_03 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LE1RD_0RC0LE_0LF0RA_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_04 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LC1RD_1LA0LC_1RD1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_05 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB0RF_1RC1LB_0LB0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_06 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB1RF_1RC1LB_1LF0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_07 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB1RF_1RC1LB_1LF0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19550_08 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LF1RD_1RE0LE_0RC0RB_0LD1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19550_09 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_1LB1RE_0RD0LF_0LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LE_1LE1RD_1RB1LE_0LD0RF_0RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19550_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LE0LD_1LC0LG_1LA0RF_1RE1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0RE0RD_1RC0RG_1RA0LF_1LE1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19550_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LE0LD_1LC0LG_1LA0RF_1RE1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0RE0RD_1RC0RG_1RA0LF_1LE1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19550_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LE0LD_1LC0LG_1LA0RF_1RE1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0RE0RD_1RC0RG_1RA0LF_1LE1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19550_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LE0LD_1LC1LG_1LA0RF_1RE1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0RE0RD_1RC1RG_1RA0LF_1LE1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19550_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_1LE0RA_1LB0LG_1RC1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0RD_1RE0LA_1RB0RG_1LC1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
