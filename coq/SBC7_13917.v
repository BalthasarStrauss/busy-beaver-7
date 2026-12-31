(* SBC7_13917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13917_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA1RG_0RC1LD_1RB0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13917_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA1RG_0RC1LD_1RB0LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13917_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA1RG_0RC1LD_1RB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13917_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA1RG_0RC1LD_1RB1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13917_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0LD_0LA0RA_1LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD0RD_0RA0LA_1RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13917_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0RC_1LA0RC_1LF1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD0LC_1RA0LC_1RF1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13917_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RA_0LA1LE_0RF1LD_1LD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13917_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RA_0LA1RE_0RF1LF_1LD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_13917_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RB_1LD1RA_---0LF_1LC1LG_0LE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13917_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RE_0LC0RG_0RF0LD_1LG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13917_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD0LA_1LA0LG_0RF0RA_1LC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD0RA_1RA0RG_0LF0LA_1RC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13917_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD0LA_1LA0LG_0RF0RA_1LC0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD0RA_1RA0RG_0LF0LA_1RC0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13917_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD1LA_1LA0LG_1LD1RF_0LF0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD1RA_1RA0RG_1RD1LF_0RF0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13917_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD1LA_1LA0LG_1LD1RF_0LF0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD1RA_1RA0RG_1RD1LF_0RF0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_13917_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD1LA_1LA0RG_1LD1RF_0LF0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD1RA_1RA0LG_1RD1LF_0RF0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
