(* SBC7_4306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_4306_00 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1LD0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1RD0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4306_01 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1RB0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1LB0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4306_02 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1RB0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1LB0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4306_03 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RA0LD_1LB1RF_1RF0RE_0RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4306_04 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD0LD_1LB0RD_1RF---_0RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4306_05 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RE0LD_1LA---_1LG1RF_1LC0RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1LE0RD_1RA---_1RG1LF_1RC0LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4306_06 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RD1RC_1LE0RE_1RB0LD_0LB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0LD1LC_1RE0LE_1LB0RD_0RB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4306_07 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RD1RC_1LE0RE_1RB0LD_0LB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0LD1LC_1RE0LE_1LB0RD_0RB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4306_08 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RD1RC_1LE0RE_1RB0LF_0LB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0LD1LC_1RE0LE_1LB0RF_0RB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4306_09 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RD1RC_1LE0RE_1RB0LF_0LB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0LD1LC_1RE0LE_1LB0RF_0RB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4306_10 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RF0LD_0LE1RE_1LA1LB_1LD1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0LF0RD_0RE1LE_1RA1RB_1RD1LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4306_11 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RF1RD_0RE---_1LA1RC_0LA0RG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4306_12 : ~halts (TM_from_str "1RB0LG_0LC1LF_0RF1RD_0RE---_1LF1RG_0LA0RC_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4306_13 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE1LD_1LB0RB_0RD0LA_0RF1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE1RD_1RB0LB_0LD0RA_0LF1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4306_14 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE1LD_1LB0RB_0RD0LG_0RA---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE1RD_1RB0LB_0LD0RG_0LA---_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.
