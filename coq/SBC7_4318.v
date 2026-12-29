(* SBC7_4318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4318_00 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RE_1RE1LF_0RF0LA_1LG0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LE_1LE1RF_0LF0RA_1RG0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4318_01 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RE_1RE1LF_0RF0LA_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LE_1LE1RF_0LF0RA_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_02 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LC_0LA1LE_0LG1RD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RC_0RA1RE_0RG1LD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_03 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_0LG1RD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_0RG1LD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_04 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_1LF1RD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_1RF1LD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_05 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_1LF1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_1RF1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_06 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_1RC1RD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_1LC1LD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_07 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_1RC1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_1LC1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_08 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_1RE1RD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_1LE1LD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4318_09 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE0LG_0LA1LE_1RE1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LF_1RE0RG_0RA1RE_1LE1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4318_10 : ~halts (TM_from_str "1RB0LG_0RC---_0RD---_1RE1LF_0RF0LA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4318_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4318_12 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_4318_13 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1RE1RB_1RF0LD_1RG0LA_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_4318_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1RE1RB_1RF0RC_1RG0LA_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.
