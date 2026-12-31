(* SBC7_8444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8444_00 : ~halts (TM_from_str "1RB1LE_0LC---_1RG1RD_0LA0LB_1LF0RF_0LC1RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LG1LD_0RA0RB_1RF0LF_0RC1LG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8444_01 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LA1RD_0RE0LF_1LC0RC_0LB0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RA1LD_0LE0RF_1RC0LC_0RB0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8444_02 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LG0RD_1LA0LB_0RF---_1LC0RC_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RG0LD_1RA0RB_0LF---_1RC0LC_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_8444_03 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RD1LB_0RE0RD_0LG0RF_1RD0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_8444_04 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RD1LB_0RE0RD_0LG0RF_1RD0LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_8444_05 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RD1LB_0RE0RD_1LG0RF_1RD0LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8444_06 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RE0LD_0RE0RA_0LF0RG_1LC0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8444_07 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RF1LD_0RA0LG_1LB---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8444_08 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RF1RD_0LA---_1LB0LG_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_8444_09 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RG1RD_0LD0LE_1LF0RC_1LB0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_1LG1LD_0RD0RE_1RF0LC_1RB0RF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_8444_10 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1LD_0RE0LF_1LG1RF_0RD1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1RD_0LE0RF_1RG1LF_0LD1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_8444_11 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1LD_0RE0RC_1LG1RF_0RD1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1RD_0LE0LC_1RG1LF_0LD1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_8444_12 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1LD_0RE0RE_1LG1RF_0RD1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1RD_0LE0LE_1RG1LF_0LD1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8444_13 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1RD_0RE---_1LF0RC_0LA1LG_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1LD_0LE---_1RF0LC_0RA1RG_0LG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8444_14 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1RD_0RE---_1LF0RC_0RG0LF_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1LD_0LE---_1RF0LC_0LG0RF_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
