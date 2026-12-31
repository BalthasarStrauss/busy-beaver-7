(* SBC7_10759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10759_00 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LF_1RE0RD_0RF0RA_1LG1RG_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10759_01 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_0RE0LF_1LF0RF_0LC0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_0LE0RF_1RF0LF_0RC0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10759_02 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_0RE0LF_1LF0RF_0LC0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_0LE0RF_1RF0LF_0RC0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10759_03 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_0RE0LF_1LF0RF_0LC1RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_0LE0RF_1RF0LF_0RC1LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10759_04 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_0RE0LF_1LF0RF_0LC1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_0LE0RF_1RF0LF_0RC1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10759_05 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_0RE0LF_1LF1LC_0LC0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10759_06 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_1LE0RE_0LC1RF_0RD0LE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10759_07 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_1LE0RE_0LC1RF_0RD0LE_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10759_08 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD---_0RF0LE_1RD1LB_0RG0RD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10759_09 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD---_1LF0RE_1RD0RG_1LB1LD_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD---_1RF0LE_1LD0LG_1RB1RD_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10759_10 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD---_1LF0RE_1RD0RG_1LB1LD_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD---_1RF0LE_1LD0LG_1RB1RD_1LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10759_11 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD1LB_1RE0RD_1LF0RA_1LG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD1RB_1LE0LD_1RF0LA_1RG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10759_12 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD1LG_1RF0RE_0RD---_1LA1RA_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10759_13 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD1LG_1RF0RE_0RD---_1LA1RA_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10759_14 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0LG_1LE0RE_0LF1RB_1RB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD0RG_1RE0LE_0RF1LB_1LB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
