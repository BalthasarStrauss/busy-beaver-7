(* SBC7_11111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11111_00 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD0RA_0RA0LE_1LA---_0LG1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1RD0LA_0LA0RE_1RA---_0RG1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11111_01 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD0RA_0RA0LE_1LA0LD_1LG1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1RD0LA_0LA0RE_1RA0RD_1RG1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_11111_02 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD0RA_0RC0LE_0RF---_0LG1RA_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1RD0LA_0LC0RE_0LF---_0RG1LA_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_11111_03 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RA0LD_0RE1LB_0RC0LB_0LG1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_04 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE0LF_1LB1LE_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE0RF_1RB1RE_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_05 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE0RF_1LB1LE_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE0LF_1RB1RE_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_06 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE1LF_1LB1LE_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE1RF_1RB1RE_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_07 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE1LF_1LB1LE_0LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE1RF_1RB1RE_0RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_08 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE1RA_1LB1LE_0LE0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE1LA_1RB1RE_0RE0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_09 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE1RC_1LB1LE_0LE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE1LC_1RB1RE_0RE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11111_10 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1LE1RC_1LB1LE_0LE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1RE1LC_1RB1RE_0RE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11111_11 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RE0LD_0LB0LG_1RF1RC_0RA0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11111_12 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RE0LD_0LB0LG_1RF1RC_0RA0LA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11111_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0LD_1LB---_1LF0RA_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RE0RD_1RB---_1RF0LA_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11111_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0LD_1LB---_1LF0RA_1LA1RE_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RE0RD_1RB---_1RF0LA_1RA1LE_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
