(* SBC7_5100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5100_00 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RF_1RE1RA_1RF---_0LG1RA_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5100_01 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RF_1RE1RA_1RF---_1LA1RA_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5100_02 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LA_1LE0RG_0RC0LF_1LC---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RA_1RE0LG_0LC0RF_1RC---_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5100_03 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_0RE0LB_1LF0RF_0LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5100_04 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5100_05 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5100_06 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_5100_07 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5100_08 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5100_09 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5100_10 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_5100_11 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RA_1LB0LF_1LE---_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LA_1RB0RF_1RE---_1LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_5100_12 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LF_0RE0RA_1LF---_1LB0LE_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RF_0LE0LA_1RF---_1RB0RE_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_5100_13 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LF_0RE0RA_1LF---_1LB0LE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RF_0LE0LA_1RF---_1RB0RE_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5100_14 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1RB_0RE---_1LF0RC_0LB1LE_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1LB_0LE---_1RF0LC_0RB1RE_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
