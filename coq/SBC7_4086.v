(* SBC7_4086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4086_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RF0LD_0LE0RC_1LC1LD_0RA0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4086_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RF0RD_---0RE_0RB1RF_1LA1LF_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4086_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RF1RD_0LE0RD_1LA1RE_0LE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4086_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RG0RD_0RB1RE_1LA0LA_1LE---_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4086_04 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LD0RC_0RE0RC_1RF---_1LG1RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0RD0LC_0LE0LC_1LF---_1RG1LD_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4086_05 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4086_06 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4086_07 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4086_08 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RD0RC_1LE1RC_0LB0LG_1RF0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LD0LC_1RE1LC_0RB0RG_1LF0RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4086_09 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RD1RC_1LE1RC_0LB---_1LD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LD1LC_1RE1LC_0RB---_1RD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4086_10 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RD1RC_1LE1RC_0LB0RG_1LD0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LD1LC_1RE1LC_0RB0LG_1RD0RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4086_11 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LD0RD_0RG0LE_1LA---_0LC0RE_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1RD0LD_0LG0RE_1RA---_0RC0LE_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4086_12 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LD0RD_0RG0LE_1LA---_0LC1RE_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1RD0LD_0LG0RE_1RA---_0RC1LE_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4086_13 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LD1LC_0RE---_1LG1RF_0RE0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1RD1RC_0LE---_1RG1LF_0LE0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4086_14 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LD1LD_0RE---_1LG1RF_0RE0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1RD1RD_0LE---_1RG1LF_0LE0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
