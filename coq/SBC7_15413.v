(* SBC7_15413.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15413) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15413_00 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LG_0RB0LD_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RG_0LB0RD_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15413_01 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RE0RD_0RB---_1LA0LB_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1LE0LD_0LB---_1RA0RB_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15413_02 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RF0LD_0LE0RC_0RC0LG_1LE1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1LF0RD_0RE0LC_0LC0RG_1RE1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15413_03 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RF0LD_0LE0RC_1RA0LG_1LE1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1LF0RD_0RE0LC_1LA0RG_1RE1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15413_04 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE1RD_0RC0LE_0LA0LF_0RG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE1LD_0LC0RE_0RA0RF_0LG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15413_05 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE1RD_0RC0LF_0LA0LD_---0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE1LD_0LC0RF_0RA0RD_---0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15413_06 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE1RD_0RC0LF_0LA0LD_---0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE1LD_0LC0RF_0RA0RD_---0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15413_07 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE1RD_0RC0LF_0LA0LD_---0RA_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE1LD_0LC0RF_0RA0RD_---0LA_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15413_08 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE1RD_0RC0LF_0LA0RB_---0RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE1LD_0LC0RF_0RA0LB_---0LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15413_09 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE1RD_0RC0LF_0LA0RB_---0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE1LD_0LC0RF_0RA0LB_---0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15413_10 : ~halts (TM_from_str "1RB1LC_0LC1RA_0LA1RD_0RE0LD_1LC1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15413_11 : ~halts (TM_from_str "1RB1LC_0LC1RA_0LA1RD_0RE0RB_1LC1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15413_12 : ~halts (TM_from_str "1RB1LC_0LC1RB_0LE1RD_0RC1LF_0RF0LG_1LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LB_0RE1LD_0LC1RF_0LF0RG_1RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15413_13 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LE1RD_0RC1LF_0RF0LG_1LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RE1LD_0LC1RF_0LF0RG_1RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15413_14 : ~halts (TM_from_str "1RB1LC_0LC1RD_0RF1LD_0LE0RE_1LB1RG_0LG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
