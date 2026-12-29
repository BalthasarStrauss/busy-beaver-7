(* SBC7_6261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_6261_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0RD_1LA0RE_0LF1RG_1LG1RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_6261_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD1LC_1LE1LG_1LA0LG_0RE0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD1RC_1RE1RG_1RA0RG_0LE0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6261_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD1LC_1RD1RE_0LA0RA_0RG1RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_6261_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_1LE---_1RB0LA_0LG1RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6261_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_1LE0RA_1LF0LG_1RB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_1RE0LA_1RF0RG_1LB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6261_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_1LE0RF_1LF0LG_1RB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_1RE0LF_1RF0RG_1LB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6261_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_1LE1LG_1LF0LC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_1RE1RG_1RF0RC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6261_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_1LE1LG_1LF0LC_1RB0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_1RE1RG_1RF0RC_1LB0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6261_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG0LD_1LE0RA_1LA1LC_0LE1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG0RD_1RE0LA_1RA1RC_0RE1RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6261_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG0LD_1LE1LE_1LA1LC_0LE1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG0RD_1RE1RE_1RA1RC_0RE1RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_6261_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG1LD_0LE---_1LA0RC_0RE0LC_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG1RD_0RE---_1RA0LC_0LE0RC_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6261_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6261_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6261_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6261_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
