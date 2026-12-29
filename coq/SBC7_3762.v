(* SBC7_3762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3762_00 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD0RF_1LE1LA_1LA0LE_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_0LD0LF_1RE1RA_1RA0RE_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3762_01 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD0RF_1LE1LA_1LA0LG_1LD1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_0LD0LF_1RE1RA_1RA0RG_1RD1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3762_02 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD---_1RE0RA_1LA0RD_1LG1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1RD---_1LE0LA_1RA0LD_1RG1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3762_03 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD0RE_1LA1RB_1RC0RG_1LD---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3762_04 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD0RE_1LA1RB_1RC0RG_1LD---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3762_05 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3762_06 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3762_07 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1LE0LF_0RA1LF_1LG1RE_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD---_1RE0RF_0LA1RF_1RG1LE_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3762_08 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1LE0LF_0RA1LF_1LG1RE_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD---_1RE0RF_0LA1RF_1RG1LE_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3762_09 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1LE0RE_0RG0LF_1LE0LF_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3762_10 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LD_1LE0LF_0RA1LF_1LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RD_1RE0RF_0LA1RF_1RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3762_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LD_1LE0LF_0RD1LF_1LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RD_1RE0RF_0LD1RF_1RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3762_12 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LD_1LE0LG_0RA1LF_1LC---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RD_1RE0RG_0LA1RF_1RC---_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3762_13 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LD_1LE0LG_0RA1LF_1LC---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RD_1RE0RG_0LA1RF_1RC---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3762_14 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LE_1LE0RA_1LG0LF_1LC---_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RE_1RE0LA_1RG0RF_1RC---_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
