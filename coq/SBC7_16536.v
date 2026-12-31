(* SBC7_16536.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16536) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010010 d1a=- *)
Lemma sbc7_16536_00 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD0RA_0LE0LA_1LF0RA_1LC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD0LA_0RE0RA_1RF0LA_1RC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16536_01 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD0RB_1LE1RA_0LF---_1RG0LA_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16536_02 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RF_1RB0LB_1RC0RB_0LG---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16536_03 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RF_1RB1RC_1RC0RB_0LG---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16536_04 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1RB_0RE0LF_1LD1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1LB_0LE0RF_1RD1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16536_05 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16536_06 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1LC_1LE1RB_0LF---_0LA0LE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1RC_1RE1LB_0RF---_0RA0RE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16536_07 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1RA_1LE1RB_0LF---_0LA0LE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1LA_1RE1LB_0RF---_0RA0RE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16536_08 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1RB_1LE1LB_0LF---_0LA0LE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1LB_1RE1RB_0RF---_0RA0RE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16536_09 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1RB_1LE1LB_0LF---_0LA0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1LB_1RE1RB_0RF---_0RA0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16536_10 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RF_0LE0LB_0RF1LC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LF_0RE0RB_0LF1RC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16536_11 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RF_0LE0LB_1LB1LC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LF_0RE0RB_1RB1RC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16536_12 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RF_0LE0LB_1RB1LC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LF_0RE0RB_1LB1RC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16536_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RB_0RE0LF_0LB1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LB_0LE0RF_0RB1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16536_14 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RB_0RE0LF_1LD1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LB_0LE0RF_1RD1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
