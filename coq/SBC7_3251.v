(* SBC7_3251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3251_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA0RG_1LF0RA_0LA0LD_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_0RA0LG_1RF0LA_0RA0RD_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3251_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA1LG_1LF0RA_0LA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_0RA1RG_1RF0LA_0RA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3251_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA1LG_1LF0RA_0RG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_0RA1RG_1RF0LA_0LG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3251_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA1LG_1LF0RG_0LA0LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_0RA1RG_1RF0LG_0RA0RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3251_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA1LG_1LF0RG_0RG0LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_0RA1RG_1RF0LG_0LG0RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3251_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA1RG_1LF0RA_0LA0LD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_0RA1LG_1RF0LA_0RA0RD_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3251_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RD_1RE0LG_1RF1RF_1LD0RB_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3251_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RD_1RE0LG_1RF1RG_0LE0RB_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3251_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RD_1RE0LG_1RF1RG_1LD0RB_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_3251_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RE_0LA0LE_1RF0RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LE_0RA0RE_1LF0LA_1RF0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_3251_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RE_0LA1RD_1RF0RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LE_0RA1LD_1LF0LA_1RF0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_3251_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RE_0LA1RG_1RF0RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LE_0RA1LG_1LF0LA_1RF0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_3251_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RE_0LD0LE_1RF0RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LE_0RD0RE_1LF0LA_1RF0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3251_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RE_0LE1LD_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3251_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RE_0LE1LE_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
