(* SBC7_2838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2838_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB1LE_0LD1RA_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2838_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB1LE_0LD1RA_---0RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2838_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB1LE_0RE0LC_---1RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2838_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RE0LB_1RC---_1RC0RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2838_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_---1LE_0LG1LF_1RA1LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_---1RE_0RG1RF_1LA1RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2838_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0LG1LE_0LC1LF_1RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0RG1RE_0RC1RF_1LA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2838_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0LG1LE_0LC1LF_1RA1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0RG1RE_0RC1RF_1LA1RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2838_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_1RC1LE_0LC1LF_1RA0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_1LC1RE_0RC1RF_1LA0RG_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2838_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_1RC1LE_0LC1LF_1RA1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_1LC1RE_0RC1RF_1LA1RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2838_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_1RC1LE_0LC1LF_1RA1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_1LC1RE_0RC1RF_1LA1RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2838_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RE_1LB1LA_0RB1RG_1RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2838_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RF_0RC0LE_1LB0RC_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LF_0LC0RE_1RB0LC_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2838_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RA_1LF0LE_1LG0RA_1RA1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LA_1RF0RE_1RG0LA_1LA1RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2838_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RA_1LF0LE_1LG0RA_1RA1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LA_1RF0RE_1RG0LA_1LA1RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=001 *)
Lemma sbc7_2838_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD1LD_1LE1RF_0LB0LD_0LG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD1RD_1RE1LF_0RB0RD_0RG0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.
