(* SBC7_11335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11335_00 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LD_1LE1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RD_1RE1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11335_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LF_1LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RF_1RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11335_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LF_1LE1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RF_1RE1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11335_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LF_1LE1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RF_1RE1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11335_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RF_1LB1LD_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LF_1RB1RD_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11335_05 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RF_1LB1LD_1RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LF_1RB1RD_1LD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11335_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF1LD_0LE0RC_1LC0LB_0RA0RF_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11335_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF1LD_0LE0RC_1LC0LB_1RA0RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11335_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RG0RA_1RE0RA_1LF---_1LB1LF_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LG0LA_1LE0LA_1RF---_1RB1RF_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11335_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_---1LD_0LE0RF_1LF0LB_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11335_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1RA_1RE1LF_0RB0RB_0LE1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11335_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1RA_1RE1LF_0RB0RB_0LE1RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11335_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1RC_1RG1LE_0LG1RF_---0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11335_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1RC_1RG1LE_0LG1RF_---1RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11335_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC---_1RF0LE_1RG0RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
