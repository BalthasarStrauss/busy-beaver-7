(* SBC7_3853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3853_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_0LE1LB_1RB1LF_1LG0LD_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_0RE1RB_1LB1RF_1RG0RD_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3853_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE---_0RG0RF_1LG0RA_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3853_02 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_0RC1RF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_0LC1LF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3853_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_1LC1RF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_1RC1LF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3853_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_1LF0RE_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_1RF0LE_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3853_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_1LF1RF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_1RF1LF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3853_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LD_0RC1RF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RD_0LC1LF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3853_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_0LE1RF_1RB1LC_0LE0LG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_0RE1LF_1LB1RC_0RE0RG_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3853_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_0LE1RG_1RB1LC_0LE1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_0RE1LG_1LB1RC_0RE1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3853_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0RA_0LA0LD_1LD1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0LA_0RA0RD_1RD1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3853_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0RG_0LA0LD_1LD1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0LG_0RA0RD_1RD1LC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3853_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0RG_0LA0LD_1LD1RC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0LG_0RA0RD_1RD1LC_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3853_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0RG_0LA0LD_1LG1RC_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0LG_0RA0RD_1RG1LC_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_3853_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_0LE0RA_1RG1RF_1LD1RE_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3853_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_0LE1RA_1RF1LC_0RC0LG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_0RE1LA_1LF1RC_0LC0RG_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
