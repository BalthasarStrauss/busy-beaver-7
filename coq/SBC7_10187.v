(* SBC7_10187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10187_00 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RA_1LE0RF_0LF0RG_0LA0RD_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LA_1RE0LF_0RF0LG_0RA0LD_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10187_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RA_1LE0RF_0LF0RG_0LA0RF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LA_1RE0LF_0RF0LG_0RA0LF_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10187_02 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RA_1LE0RF_0LF0RG_0LA1LC_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LA_1RE0LF_0RF0LG_0RA1RC_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10187_03 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1LE1RA_0LF0RE_0LA0RB_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10187_04 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1LE1RA_0LF0RG_0LA0RB_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10187_05 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RC_0LE1RE_1RF0RB_1LF0LA_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10187_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RD_1LE1RA_0LF0RE_0LA0RB_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10187_07 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RE_0LE0RF_1RF0RD_0LA1LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LE_0RE0LF_1LF0LD_0RA1RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10187_08 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RE_0LE0RF_1RF1RA_0LA1LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LE_0RE0LF_1LF1LA_0RA1RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10187_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RE_0LE1RB_1RF0RD_0LA1LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LE_0RE1LB_1LF0LD_0RA1RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10187_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RE_0LE1RB_1RF1RA_0LA1LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LE_0RE1LB_1LF1LA_0RA1RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_10187_11 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE1RB_0LA1LE_1LE0RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LF_1RE1LB_0RA1RE_1RE0LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10187_12 : ~halts (TM_from_str "1RB1LG_0RC---_1LB1LD_0RE0LF_1LF1RD_0LA0RA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RB1RD_0LE0RF_1RF1LD_0RA0LA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10187_13 : ~halts (TM_from_str "1RB1LG_0RC---_1LB1LD_0RE0LF_1LF1RD_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RB1RD_0LE0RF_1RF1LD_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10187_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LB1LD_0RE0LF_1LF1RD_0LA0RA_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RB1RD_0LE0RF_1RF1LD_0RA0LA_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
