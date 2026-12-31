(* SBC7_10144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10144_00 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RD1RD_0RE0LF_1LF0RB_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LD1LD_0LE0RF_1RF0LB_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10144_01 : ~halts (TM_from_str "1RB1LG_0LC0RC_0LA1RD_0RE0LF_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LC_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10144_02 : ~halts (TM_from_str "1RB1LG_0LC0RC_0RE1RD_0RE---_1LF1RA_0LA0LB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10144_03 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RE1LD_0LB---_1LF1RG_1LA0LF_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LC_1LE1RD_0RB---_1RF1LG_1RA0RF_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10144_04 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RE1RD_1RE---_1LF0RA_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10144_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_1LE0RA_1LF0LE_0RC0LD_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_1RE0LA_1RF0RE_0LC0RD_1LG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10144_06 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_1LE1RG_1LF0RA_0RC0LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_1RE1LG_1RF0LA_0LC0RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10144_07 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1RD_1RE---_1LF0RA_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10144_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1RD_1RE0RA_1LF1LC_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10144_09 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1RD_0RE---_0RF0RB_1LB1RE_0LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10144_10 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1RD_0RE0LF_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10144_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LF0RD_0RE1LB_1LC0RF_1LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_0RF0LD_0LE1RB_1RC0LF_1RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10144_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LF0RD_0RE1LB_1LC0RF_1LA1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_0RF0LD_0LE1RB_1RC0LF_1RA1RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10144_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LF0RD_0RE1LB_1LC1RC_1LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_0RF0LD_0LE1RB_1RC1LC_1RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10144_14 : ~halts (TM_from_str "1RB1LG_0LC0RD_0RA1RD_1RE---_1LF0RA_0LC0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
