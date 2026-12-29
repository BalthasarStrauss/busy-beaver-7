(* SBC7_2960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2960_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LD_1LC0RA_1RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2960_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RG_0LE0RA_1LF1RE_1RD0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2960_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_0LE0RA_1LA1LF_1LA---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_0RE0LA_1RA1RF_1RA---_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2960_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_0LF1LE_0RG0LF_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_0RF1RE_0LG0RF_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2960_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_1LE0RA_0RE1LF_1LA---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_1RE0LA_0LE1RF_1RA---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2960_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_1LE0RA_0RG1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_1RE0LA_0LG1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2960_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_1LE0RA_1LA1LF_1LA---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_1RE0LA_1RA1RF_1RA---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2960_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LA_1LF1LE_0RF1LF_1LA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RA_1RF1RE_0LF1RF_1RA0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2960_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LE_1LF1LE_1LA0LF_0RD0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RE_1RF1RE_1RA0RF_0LD0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2960_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LE_1RE0LC_0RF0RA_1RB0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_2960_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LG_---0LE_1RB0LF_1LE1LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RG_---0RE_1LB0RF_1RE1RA_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=010 d1a=- *)
Lemma sbc7_2960_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_0LF1LE_0LB0RF_1LA1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_0RF1RE_0RB0LF_1RA1RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_2960_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1LF1LE_0LF0LF_1LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1RF1RE_0RF0RF_1RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_2960_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1LF1LE_0LF0RD_1LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1RF1RE_0RF0LD_1RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_2960_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1LF1LE_1RD0LF_1LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1RF1RE_1LD0RF_1RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
