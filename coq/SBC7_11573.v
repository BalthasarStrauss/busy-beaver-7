(* SBC7_11573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11573_00 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0LA0RE_1LA0LF_0LD1LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LG_0RA0LE_1RA0RF_0RD1RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11573_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0LA1LE_0LF0LB_1LE1LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LG_0RA1RE_0RF0RB_1RE1RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11573_02 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0LA1LE_0LF1LB_1LE1LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LG_0RA1RE_0RF1RB_1RE1RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11573_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0LA1RE_0LF0LE_1LG1LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LG_0RA1LE_0RF0RE_1RG1RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11573_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0RE0LF_1RC0LF_1LE1LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_11573_05 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LE_0LE1LC_0RG0LF_1LC1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RE_0RE1RC_0LG0RF_1RC1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11573_06 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_0LA0RF_1LD1RG_0RE0LC_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11573_07 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_0LA0RF_1LD1RG_0RE0LE_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11573_08 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_0LA1LD_0RF0RG_1RA0LC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_11573_09 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LE1LC_0RG0LF_1LC1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RG_0RE1RC_0LG0RF_1RC1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11573_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_0LE0LD_1RB0LF_1LB1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_0RE0RD_1LB0RF_1RB1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11573_11 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_0LE0LD_1RB0LF_1LB1LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_0RE0RD_1LB0RF_1RB1RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11573_12 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_0LE0LD_1RB0LF_1RF1LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_0RE0RD_1LB0RF_1LF1RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11573_13 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RB_0LE1RB_0RA1LF_1RE0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LB_0RE1LB_0LA1RF_1LE0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11573_14 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0LA_0LF1RD_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
