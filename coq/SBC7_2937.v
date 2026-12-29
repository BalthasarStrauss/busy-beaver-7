(* SBC7_2937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2937_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LG1LE_---1LA_0RA0LA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RG1RE_---1RA_0LA0RA_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2937_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LG1LE_---1LA_0RA0LA_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RG1RE_---1RA_0LA0RA_1LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_2937_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_1LE0LE_1RG1LA_0LA0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_1RE0RE_1LG1RA_0RA0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2937_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_1LE0RA_1LA0LE_1RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_1RE0LA_1RA0RE_1LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_2937_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_1LG0LE_---1LA_0LA0RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_1RG0RE_---1RA_0RA0LA_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2937_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0LE1LA_0RA0LC_1RD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0RE1RA_0LA0RC_1LD0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2937_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0LE1LA_0RA0LC_1RD0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0RE1RA_0LA0RC_1LD0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2937_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0LE1LA_0RA0LG_1RD0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0RE1RA_0LA0RG_1LD0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2937_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_1LE1LA_1LA0LG_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_1RE1RA_1RA0RG_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2937_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_1LE1LA_1LA0LG_1LB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_1RE1RA_1RA0RG_1RB0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2937_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LF_0RE---_1LB0RA_0RE1LG_1RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2937_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LF_1LE---_1RG1LB_0RG1LE_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2937_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LF_1LE---_1RG1LB_0RG1LE_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2937_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LG_1LA1LE_0RC0LB_1RG---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2937_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RC_0LE0LF_1LA0RD_0RB0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
