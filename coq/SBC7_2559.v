(* SBC7_2559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2559_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1RF_1LF1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_2559_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LE_1LE1RF_1RD1LC_0LF1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_2559_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LE_1LE1RF_1RD1LC_0RA1RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_2559_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LE_1LE1RF_1RD1LC_0RA1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2559_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LG_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2559_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RE_0RE0LF_1LF0RG_0LA1LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2559_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RE_0RE0LF_1LF0RG_0LA1RE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0LG_0LA1LE_0LG1RD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0RG_0RA1RE_0RG1LD_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0LG_0LA1LE_0LG1RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0RG_0RA1RE_0RG1LD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0LG_0LA1LE_1LF1RD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0RG_0RA1RE_1RF1LD_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0LG_0LA1LE_1LF1RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0RG_0RA1RE_1RF1LD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0LG_0LA1LE_1RC1RD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0RG_0RA1RE_1LC1LD_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0LG_0LA1LE_1RC1RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0RG_0RA1RE_1LC1LD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_1LF1RG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_1RF1LG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2559_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_1RE0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_1LE0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
