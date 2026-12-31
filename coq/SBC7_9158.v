(* SBC7_9158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9158_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RB_1LE1RA_0LB0LF_0LA1RA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9158_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RB_1LE1RA_0LB0LF_0LA1RA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9158_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RB_1LE1RA_0LB0LF_0LA1RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_9158_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_0LA0RA_1LD0RF_---1RB_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LF_0RA0LA_1RD0LF_---1LB_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_9158_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_0LA0RA_1LD1LB_---1RB_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LF_0RA0LA_1RD1RB_---1LB_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_9158_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_0LA0RA_1LD1LB_0LD1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LF_0RA0LA_1RD1RB_0RD1LB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_9158_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_0LA0RA_1LD1LB_1LC1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LF_0RA0LA_1RD1RB_1RC1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9158_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_0RE1LC_1LF0LB_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LF_0LE1RC_1RF0RB_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9158_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1LE_0RE0LB_1LF0RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1RE_0LE0RB_1RF0LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9158_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LC0RF_0LA0LB_0LE---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9158_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LC0RF_0LA1RD_0LE---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9158_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LE0RF_0LA0LB_0LE---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9158_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LE0RF_0LA1RD_0LE---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9158_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE0LA_0LA0LF_0RC---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9158_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE0LA_0LA0RF_---0LD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
