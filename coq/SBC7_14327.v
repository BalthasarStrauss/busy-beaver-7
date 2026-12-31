(* SBC7_14327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_14327_00 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RD1RC_1LE0RE_1RB0LB_0LB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0LD1LC_1RE0LE_1LB0RB_0RB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14327_01 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LA0RD_0LE1RB_1RF1LC_0RC0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1RA0LD_0RE1LB_1LF1RC_0LC0RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14327_02 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LA1LD_0LE0RD_1RF0LB_1RC0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1RA1RD_0RE0LD_1LF0RB_1LC0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14327_03 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LA1LD_0LE0RD_1RF0LB_1RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1RA1RD_0RE0LD_1LF0RB_1LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_04 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LD0RC_0LE0RD_1RA1LF_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1RD0LC_0RE0LD_1LA1RF_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_05 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE1LD_1LB0RB_0RD0LA_1RA---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE1RD_1RB0LB_0LD0RA_1LA---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14327_06 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_07 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RF1LD_1LE0RB_0LC0RA_0RD---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LF1RD_1RE0LB_0RC0LA_0LD---_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_08 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_09 : ~halts (TM_from_str "1RB0LG_0LC1LG_0LA0RD_1LE1LD_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RG_0RA0LD_1RE1RD_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14327_10 : ~halts (TM_from_str "1RB0LG_0LC1LG_0LA0RD_1RE0LC_1LF1RB_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RG_0RA0LD_1LE0RC_1RF1LB_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_14327_11 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LF0RD_1RE0LG_0RC0RB_1LA---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_12 : ~halts (TM_from_str "1RB0LG_0LC1RA_1RF0RD_0LE0RF_1LB1RC_0RE1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14327_13 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LA0RD_1RE0RA_1LF1LA_---1LC_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LB_1RA0LD_1LE0LA_1RF1RA_---1RC_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14327_14 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LB_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
