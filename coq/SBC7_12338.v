(* SBC7_12338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12338_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1LF_---0RA_0RG0RC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1RF_---0LA_0LG0LC_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12338_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1LF_---0RA_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1RF_---0LA_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12338_02 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1RB_---0RA_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1LB_---0LA_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12338_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1RB_---0RA_0RG0RC_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1LB_---0LA_0LG0LC_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12338_04 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_1RC0LB_---0RA_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_1LC0RB_---0LA_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12338_05 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF0LD_1LE0RC_0LC0LE_0RA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF0RD_1RE0LC_0RC0RE_0LA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12338_06 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF1LD_1LE0RF_0LC0RC_0RA0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF1RD_1RE0LF_0RC0LC_0LA0LE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12338_07 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF1LD_1LE0RF_0LC1LE_0RA0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF1RD_1RE0LF_0RC1RE_0LA0LE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12338_08 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF1LD_1RE0RF_0LC1LE_0RA0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF1RD_1LE0LF_0RC1RE_0LA0LE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12338_09 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RG1LD_1LE---_1RF1LG_1LE0RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LG1RD_1RE---_1LF1RG_1RE0LC_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_12338_10 : ~halts (TM_from_str "1RB1RG_1LC0LG_---0LD_1LE0LB_1RF0LF_1RA0LA_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_12338_11 : ~halts (TM_from_str "1RB1RG_1LC0LG_---0LD_1LE1LB_1RF1RA_1RA0RE_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_---0RD_1RE1RB_1LF1LA_1LA0LE_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;0;1;0] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_12338_12 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RB0LD_0LE---_1RF1LB_0RE0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LB0RD_0RE---_1LF1RB_0LE0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_12338_13 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RB0LD_0LE---_1RF1LB_1LA0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LB0RD_0RE---_1LF1RB_1RA0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12338_14 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RB0RD_0RE1RD_1LF1LB_0LA---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LB0LD_0LE1LD_1RF1RB_0RA---_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
