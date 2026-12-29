(* SBC7_7290.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7290) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7290_00 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LB0LD_1LE0LD_1RF0LC_1RG0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7290_01 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0LE_0LE1LG_1RF0LC_0RA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0RE_0RE1RG_1LF0RC_0LA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7290_02 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0LG_1LE1LB_1LA1LC_0RD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0RG_1RE1RB_1RA1RC_0LD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7290_03 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0RA_0LE0LG_1RB0LF_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0LA_0RE0RG_1LB0RF_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7290_04 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0RA_0LE0LG_1RB0LF_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0LA_0RE0RG_1LB0RF_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_7290_05 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0RG_0LE---_1LF0LC_0RC1LA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0000 d1a=1 *)
Lemma sbc7_7290_06 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1LE_1LA0LD_1RD1LA_1RG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD1RE_1RA0RD_1LD1RA_1LG1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;0;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7290_07 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1LE_1LA1RC_0LD0LG_0RF1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD1RE_1RA1LC_0RD0RG_0LF1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7290_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1LE_1LA1RC_0LD0LG_1RA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD1RE_1RA1LC_0RD0RG_1LA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7290_09 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE---_1LF1LA_0RC0LG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7290_10 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE1LB_1RB1LD_0RC0LG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7290_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE1LB_1RF1LD_0RC0LG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7290_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_0LA1RF_1LC1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7290_13 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1RD_1LE0LD_1RF1LC_1RG0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7290_14 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD0RE_1LE0LB_1RF1LC_1RA0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
