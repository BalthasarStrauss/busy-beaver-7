(* SBC7_5133.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5133) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5133_00 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD0LE_1RE1RF_0LF0RG_1LD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5133_01 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD1RA_1RE0LE_0LF1RG_1LD1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5133_02 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD1RA_1RE0LE_0LF1RG_1LD1RF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5133_03 : ~halts (TM_from_str "1RB0RC_0LB0RC_1LD1RF_1LE0LD_0LF0LG_1RA1LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0LC_1RD1LF_1RE0RD_0RF0RG_1LA1RA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5133_04 : ~halts (TM_from_str "1RB0RC_0LB0RC_1LD1RF_1LE0LD_0LF0LG_1RA1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0LC_1RD1LF_1RE0RD_0RF0RG_1LA1RB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5133_05 : ~halts (TM_from_str "1RB0RC_0LB0RC_1RD0LF_1RE0RF_1LA---_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0LC_1LD0RF_1LE0LF_1RA---_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5133_06 : ~halts (TM_from_str "1RB0RC_0LB0RC_1RD1RE_0LE0RA_1LF1RE_1RA0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5133_07 : ~halts (TM_from_str "1RB0RC_0LB0RC_1RD1RE_0LE0RA_1LF1RE_1RB0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5133_08 : ~halts (TM_from_str "1RB0RC_0LB1LA_0LF0RD_1RE---_1RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5133_09 : ~halts (TM_from_str "1RB0RC_0LB1LA_0RE1LD_1RA---_1RF0LF_0LG0RD_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5133_10 : ~halts (TM_from_str "1RB0RC_0LB1LA_1LE1RD_0RC1RB_0LF0LG_1RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RA_1RE1LD_0LC1LB_0RF0RG_1LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5133_11 : ~halts (TM_from_str "1RB0RC_0LB1LA_1LG0LD_0RE---_1RF1LC_0RC1RB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RA_1RG0RD_0LE---_1LF1RC_0LC1LB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5133_12 : ~halts (TM_from_str "1RB0RC_0LB1LA_1RE0LD_0RE1RA_0LF0RG_1LC0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5133_13 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD0LE_1RA1LD_1LF---_0LG0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_0LD0RE_1LA1RD_1RF---_0RG0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5133_14 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD0LE_1RA1LD_1LF---_0LG0LG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_0LD0RE_1LA1RD_1RF---_0RG0RG_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
