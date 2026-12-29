(* SBC7_5312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5312_00 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_1RA0LE_1LB0LE_---0LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_1LA0RE_1RB0RE_---0RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5312_01 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE0RA_0RB0LG_1LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE0LA_0LB0RG_1RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5312_02 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE0RA_1LC0LF_0LC1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE0LA_1RC0RF_0RC1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5312_03 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE0RA_1LC0LG_---1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE0LA_1RC0RG_---1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5312_04 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE0RA_1LC0LG_1RD0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE0LA_1RC0RG_1LD0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5312_05 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE0RA_1LC0RB_0LG1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE0LA_1RC0LB_0RG1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5312_06 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE0RC_1LC0LF_0LC1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE0LC_1RC0RF_0RC1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5312_07 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE1LB_0RD0LG_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE1RB_0LD0RG_---1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5312_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RB0LD_1LE1LB_1LC0LG_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LB0RD_1RE1RB_1RC0RG_---1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5312_09 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RD0LB_1RB0RE_1RF---_1RG0RD_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5312_10 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RD1RD_1RA0LE_1LF1LE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LD1LD_1LA0RE_1RF1RE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5312_11 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0RC_0LF0RA_1LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0LC_0RF0LA_1RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5312_12 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0RC_0LF0RA_1LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0LC_0RF0LA_1RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5312_13 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0RC_0LG0RA_1LC---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0LC_0RG0LA_1RC---_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5312_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0RC_0LG0RA_1LC---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0LC_0RG0LA_1RC---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
