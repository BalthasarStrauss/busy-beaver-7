(* SBC7_1226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1226_00 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RE1LD_1LE0LB_0RA1LB_0LF0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LE1RD_1RE0RB_0LA1RB_0RF0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1226_01 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1226_02 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RF1LD_1LE0RB_0LC1LG_0RD0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LF1RD_1RE0LB_0RC1RG_0LD0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1226_03 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RF1LD_1LE0RE_0LC1LG_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LF1RD_1RE0LE_0RC1RG_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1226_04 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RG1LD_0LE0LA_1LF0RC_1RE---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LG1RD_0RE0RA_1RF0LC_1LE---_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1226_05 : ~halts (TM_from_str "1RB0LB_0LC1RG_---1RD_1LE0RF_1RG0LF_0RG0RD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1226_06 : ~halts (TM_from_str "1RB0LB_0LC1RG_0RE1LD_1LB0RE_1LF0RB_1RF0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_0LE1RD_1RB0LE_1RF0LB_1LF0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1226_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_0RE1LD_1LB0RE_1LF0RE_1RF0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_0LE1RD_1RB0LE_1RF0LE_1LF0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1226_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1LC_1RE1LB_0RA0RF_0RF1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1RC_1LE1RB_0LA0LF_0LF1LE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1226_09 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1LC_1RE1LB_0RA0RF_1RG1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1RC_1LE1RB_0LA0LF_1LG1LE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1226_10 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LE0LD_0RC---_1LF0RB_1LA1LB_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RE0RD_0LC---_1RF0LB_1RA1RB_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1226_11 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LE1LD_1LB1RF_1LF0RD_0RD0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RE1RD_1RB1LF_1RF0LD_0LD0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1226_12 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LG1LD_1RE0RG_1LA0RF_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RG1RD_1LE0LG_1RA0LF_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1226_13 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LG1LD_1RE1RB_1LA0RF_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RG1RD_1LE1LB_1RA0LF_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_1226_14 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RA1LD_0RE0LF_1LA1RE_0LE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
