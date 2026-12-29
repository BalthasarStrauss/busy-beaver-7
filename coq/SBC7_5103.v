(* SBC7_5103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_5103_00 : ~halts (TM_from_str "1RB0RC_0LA0RB_0RD---_1RE1RF_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5103_01 : ~halts (TM_from_str "1RB0RC_0LA0RB_0RD1RA_1RE0LE_0LF1RG_1LD1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5103_02 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LE_1LC0RB_1LF0RB_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RE_1RC0LB_1RF0LB_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5103_03 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LE_1LC0RB_1LF0RC_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RE_1RC0LB_1RF0LC_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5103_04 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LE_1LC0RB_1LF1LD_0RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RE_1RC0LB_1RF1RD_0LE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5103_05 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LE_1LC0RB_1LF1LD_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RE_1RC0LB_1RF1RD_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5103_06 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LF_0RE0RF_0LF---_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RF_0LE0LF_0RF---_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5103_07 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LF_1LE0RB_1LC0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RF_1RE0LB_1RC0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5103_08 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LF_1LE0RF_1LC0LE_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RF_1RE0LF_1RC0RE_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5103_09 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LF_1RE0RF_1LA---_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RF_1LE0LF_1RA---_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5103_10 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LG_1LE0RG_1LC0LF_1LC---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RG_1RE0LG_1RC0RF_1RC---_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5103_11 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0RB_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0LB_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5103_12 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0RC_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0LC_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5103_13 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5103_14 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
