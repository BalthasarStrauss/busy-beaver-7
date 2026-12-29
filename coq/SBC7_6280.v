(* SBC7_6280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_6280_00 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF0LC_1RB0LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF0RC_1LB0RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6280_01 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6280_02 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6280_03 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6280_04 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6280_05 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD1LG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010101 d1a=- *)
Lemma sbc7_6280_06 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LC1LA_1LF1RG_0LG---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LE0RD_0RC1RA_1RF1LG_0RG---_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6280_07 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0RB1LE_0LG1RA_1RC---_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6280_08 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0RB1RE_0LG1RA_1RC---_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6280_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE1RD_0RE0LC_1LF1RA_0LG---_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6280_10 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1LE1RG_1RA0LD_1RB---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6280_11 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LA1LD_0LE---_0RF0LG_1LG1RE_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RA1RD_0RE---_0LF0RG_1RG1LE_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=010101 d1a=0101 *)
Lemma sbc7_6280_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD0LB_1LE0LA_1RE1RD_1RG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD0RB_1RE0RA_1LE1LD_1LG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6280_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD0RD_1LA0RE_1LA0LF_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD0LD_1RA0LE_1RA0RF_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6280_14 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD0RD_1LA0RE_1LA0LF_0LG0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD0LD_1RA0LE_1RA0RF_0RG0RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
