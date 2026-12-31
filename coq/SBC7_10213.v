(* SBC7_10213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10213_00 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LC_1LE1RB_0LF0LC_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RC_1RE1LB_0RF0RC_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10213_01 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LC_1LE1RB_0LF1LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RC_1RE1LB_0RF1RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10213_02 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LE_1LE0RF_0LF1RB_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RE_1RE0LF_0RF1LB_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10213_03 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LE_1LE0RF_0LF1RB_0LA1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RE_1RE0LF_0RF1LB_0RA1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10213_04 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1LA_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1RA_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10213_05 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1LA_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1RA_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10213_06 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1LA_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1RA_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_10213_07 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10213_08 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10213_09 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10213_10 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RB_1LE1RA_0LF---_0LA0RE_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10213_11 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RG_1LE1RB_0LF0LC_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LG_1RE1LB_0RF0RC_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_10213_12 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RG_1LE1RB_0LF1LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LG_1RE1LB_0RF1RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10213_13 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD1LE_1LB1RB_0LF---_0LA0RC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD1RE_1RB1LB_0RF---_0RA0LC_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10213_14 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD1LE_1LB1RB_0LF0LD_0LA0RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD1RE_1RB1LB_0RF0RD_0RA0LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
