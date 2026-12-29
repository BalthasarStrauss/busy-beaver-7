(* SBC7_7996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7996_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE0RG_1LF0LA_1RB0LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE0LG_1RF0RA_1LB0RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7996_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE0RG_1LF0LA_1RB0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE0LG_1RF0RA_1LB0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7996_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE0RG_1LF0LA_1RF0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE0LG_1RF0RA_1LF0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7996_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE0RG_1LF0LA_1RF0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE0LG_1RF0RA_1LF0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_7996_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE1RB_1LF0RF_0RG0LE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE1LB_1RF0LF_0LG0RE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7996_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE1RG_0LF0LB_0LA1RA_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE1LG_0RF0RB_0RA1LA_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7996_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0LG_0LF0RA_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0RG_0RF0LA_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF---_0LA1RG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF---_0RA1LG_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF---_0LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF---_0RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF---_0LA1RG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF---_0RA1LG_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF1RG_0LA1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF1LG_0RA1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RG_1LF---_0LA1RC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LG_1RF---_0RA1LC_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RG_1LF---_0LA1RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LG_1RF---_0RA1LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RG_1LF---_0LA1RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LG_1RF---_0RA1LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7996_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RG_1LF---_0LA1RC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LG_1RF---_0RA1LC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
