(* SBC7_5587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_5587_00 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD1LC_1RE0LA_0RF---_1RG1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_0RD1RC_1LE0RA_0LF---_1LG1LA_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_5587_01 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD1LC_1RE0LA_0RF---_1RG1RA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_0RD1RC_1LE0RA_0LF---_1LG1LA_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5587_02 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD1RG_1RE1LF_0RF0LA_1LC1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_0RD1LG_1LE1RF_0LF0RA_1RC1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_5587_03 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LA1LD_1RE0LA_0LC0RF_0RG---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RA1RD_1LE0RA_0RC0LF_0LG---_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5587_04 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD0LG_1RE0LA_0RF0RE_1LG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD0RG_1LE0RA_0LF0LE_1RG1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5587_05 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD0RC_0RE---_1RG0LF_1LE0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5587_06 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RE0LA_0RG0RF_1RD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LE0RA_0LG0LF_1LD1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=111 *)
Lemma sbc7_5587_07 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RE0LA_1LC0RF_0RG1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LE0RA_1RC0LF_0LG1LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=111 *)
Lemma sbc7_5587_08 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RE0LA_1LC0RF_1RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LE0RA_1RC0LF_1LG1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5587_09 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RE0LA_1RB0RF_1RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LE0RA_1LB0LF_1LG1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5587_10 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RE0LA_1RG0RF_1RD1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LE0RA_1LG0LF_1LD1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5587_11 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LD_1LE1RG_1RF0LC_1RC0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5587_12 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LE_0RE---_1RG0LF_1LE0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5587_13 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5587_14 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
