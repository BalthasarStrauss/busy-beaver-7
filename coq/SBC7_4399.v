(* SBC7_4399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4399_00 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LE_0RE1RE_0LA0LF_0RC---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RE_0LE1LE_0RA0RF_0LC---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4399_01 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LF_0RE1LE_0RF0RF_1LG1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RF_0LE1RE_0LF0LF_1RG1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4399_02 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LF_0RE1LE_1LD0RF_1LG1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RF_0LE1RE_1RD0LF_1RG1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4399_03 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LF_0RE1LF_0LA1RD_0LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RF_0LE1RF_0RA1LD_0RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4399_04 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LF_0RE1RG_0LA1RD_0LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RF_0LE1LG_0RA1LD_0RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4399_05 : ~halts (TM_from_str "1RB0LG_1LB0RC_---1RD_1RE1RF_1LF0RA_1RD0LG_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4399_06 : ~halts (TM_from_str "1RB0LG_1LB0RC_0LF1RD_0RE0LA_1LC0RC_1RD1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4399_07 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RD1LA_1RE0LE_1LF0RA_0RA1LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4399_08 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RD1LA_1RE0LE_1LF0RA_1RA0LE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4399_09 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RD1LA_1RE0LE_1LF0RA_1RA1LC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4399_10 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RD1LA_1RE0LE_1LF0RA_1RA1RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4399_11 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RF0LD_0RE---_1LA1LC_1RG1RE_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4399_12 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RF1LD_0LE0RD_1RC1LF_0LA1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LF1RD_0RE0LD_1LC1RF_0RA1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4399_13 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RF1LD_0LE0RF_1RC1LF_0LA1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LF1RD_0RE0LF_1LC1RF_0RA1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4399_14 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RG1LD_0LE---_0LF0RA_1LA0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LG1RD_0RE---_0RF0LA_1RA0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
