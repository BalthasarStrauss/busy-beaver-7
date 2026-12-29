(* SBC7_5960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_5960_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0RD_0LF1LE_0LB---_1RG0RA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0LD_0RF1RE_0RB---_1LG0LA_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5960_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0RD_0LF1LE_0LB0RG_1RD0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0LD_0RF1RE_0RB0LG_1LD0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_5960_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0RD_0LF1LE_0LB1RG_1RD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0LD_0RF1RE_0RB1LG_1LD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5960_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_0RE0LB_1RG1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_0LE0RB_1LG1RF_1LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_0LF1RG_0RA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_0LF1RG_0RA1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_0LF1RG_0RA1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_0LF1RG_0RA1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_1RB1RG_0RA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_1RB1RG_0RA1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_1RB1RG_0RA1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5960_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RA0LC_1RB1RG_0RA1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5960_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC---_0LF0LG_0RA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC---_0RF0RG_0LA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5960_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC---_0LF0LG_0RA0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC---_0RF0RG_0LA0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5960_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC---_0LF0LG_0RA1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC---_0RF0RG_0LA1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
