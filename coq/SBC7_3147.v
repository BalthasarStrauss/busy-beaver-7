(* SBC7_3147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3147_00 : ~halts (TM_from_str "1RB0LE_0LC1LD_1RF0LD_0LE0RG_1RC1LB_1LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_1LF0RD_0RE0LG_1LC1RB_1RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3147_01 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1RC_1LA0RA_0LB0LF_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1LC_1RA0LA_0RB0RF_1LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3147_02 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1RC_1LA0RA_0LB0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1LC_1RA0LA_0RB0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3147_03 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RG1LD_0RA---_0LF0RE_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LG1RD_0LA---_0RF0LE_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3147_04 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RG1LD_0RA---_0LF1RC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LG1RD_0LA---_0RF1LC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3147_05 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RG1RD_0LA---_0LF0RF_1RC1LB_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LG1LD_0RA---_0RF0LF_1LC1RB_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3147_06 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RG1RD_0LA---_0LF1LC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LG1LD_0RA---_0RF1RC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3147_07 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RG1RD_0LA---_0LF1RC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_0LG1LD_0RA---_0RF1LC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3147_08 : ~halts (TM_from_str "1RB0LE_0LC1LE_1LF0RD_0RE1LB_1RC1LE_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_1RF0LD_0LE1RB_1LC1RE_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3147_09 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RG0LD_0LE---_1RF1LB_0RB0LG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RE_1LG0RD_0RE---_1LF1RB_0LB0RG_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3147_10 : ~halts (TM_from_str "1RB0LE_0LC1LF_1LA0RD_1RC0RB_1LD---_0LG0LC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1RA0LD_1LC0LB_1RD---_0RG0RC_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3147_11 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RA1LD_0RA1RG_1LB---_0RA0RD_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3147_12 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3147_13 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RF1LD_1LE0RB_0LC0RG_0RD0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LF1RD_1RE0LB_0RC0LG_0LD0RA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3147_14 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RF1LD_1LE0RB_0LC1RG_0RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LF1RD_1RE0LB_0RC1LG_0LD---_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
