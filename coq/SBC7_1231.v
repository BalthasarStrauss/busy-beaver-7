(* SBC7_1231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1231_00 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0RA_1RE1RC_0LE0LF_1RG1LF_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_01 : ~halts (TM_from_str "1RB0LB_0RC---_0RD1LA_1LE1RC_0LF0RG_1RC1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0LD1RA_1RE1LC_0RF0LG_1LC1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1231_02 : ~halts (TM_from_str "1RB0LB_0RC---_0RD1LA_1LE1RC_0LF1RG_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0LD1RA_1RE1LC_0RF1LG_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_03 : ~halts (TM_from_str "1RB0LB_0RC---_0RD1LA_1LE1RC_0LF1RG_1RC1LD_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0LD1RA_1RE1LC_0RF1LG_1LC1RD_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1231_04 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LA0LG_0RF0LC_1RC0RB_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_05 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LA0LG_0RF0LC_1RC0RB_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_06 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LA0LG_0RF0LG_1RC0RB_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_07 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LA0LG_0RF0RF_1RC0RB_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_08 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LA0LG_1LC0RF_1RC0RB_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1231_09 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1231_10 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_11 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RF_0LE1RF_1RB1LD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_12 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RF_0LE1RF_1RB1LD_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_13 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1231_14 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC1RD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
