(* SBC7_4330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4330_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_1RD1RE_1LF1LB_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_1LD1LE_1RF1RB_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4330_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RB_1RE0LA_0LD0RF_1LE1RA_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4330_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RB_1RE0LA_0LD0RF_1LE1RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4330_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RB_1RE0LA_0LD0RF_1LE1RA_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4330_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE0RB_1RB1LF_1RF1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE0LB_1LB1RF_1LF1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4330_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE0RB_1RF1LE_0RC1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE0LB_1LF1RE_0LC1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4330_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE0RF_1RF1LE_0RC1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE0LF_1LF1RE_0LC1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4330_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RE_0RC1LF_1RC1RE_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LE_0LC1RF_1LC1LE_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_4330_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE0LD_0LA1RD_1RC0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE0RD_0RA1LD_1LC0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;0;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4330_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE0RG_0LA0LD_1RE1LE_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE0LG_0RA0RD_1LE1RE_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4330_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE0RG_0LA0LD_1RE1RC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE0LG_0RA0RD_1LE1LC_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4330_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE1RA_0LA0LD_0LB1RC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE1LA_0RA0RD_0RB1LC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4330_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE1RA_0LA0LD_1LD1RC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE1LA_0RA0RD_1RD1LC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4330_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_0LE1RF_1RF1LC_0RC0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_0RE1LF_1LF1RC_0LC0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4330_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE0RF_0LA0LF_1LE1RB_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE0LF_0RA0RF_1RE1LB_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
