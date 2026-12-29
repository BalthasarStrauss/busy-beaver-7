(* SBC7_1816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1816_00 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1816_01 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE1LF_1RA1RC_0RE0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1816_02 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE1LG_1RA1RC_0RE---_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1816_03 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RE1RD_0RC---_1LF0RA_1RA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RF_1LE1LD_0LC---_1RF0LA_1LA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1816_04 : ~halts (TM_from_str "1RB0LC_0LC0LG_0LF1RD_0RE0RA_1RF---_1LG0RA_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0RF1LD_0LE0LA_1LF---_1RG0LA_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1816_05 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RD0RB_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0LD0LB_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1816_06 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RD0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0LD0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1816_07 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RD1LB_1LE0RG_0LF---_1RA1LF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0LD1RB_1RE0LG_0RF---_1LA1RF_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1816_08 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RD1LB_1LE0RG_1RE0RF_1RA1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1816_09 : ~halts (TM_from_str "1RB0LC_0LC0LG_1LC1LD_1LE0LA_0LF0RG_0RA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1RC1RD_1RE0RA_0RF0LG_0LA---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1816_10 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RB0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LB0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1816_11 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RE1LD_1LB0RD_0RF1RA_0LA0RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1816_12 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1RE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1LE_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1816_13 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RE1LD_1LB0RF_0RD---_1LG1RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LE1RD_1RB0LF_0LD---_1RG1LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1816_14 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RF1LD_1LE0RD_0LC---_0RG1RA_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
