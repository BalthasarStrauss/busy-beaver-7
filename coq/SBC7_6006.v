(* SBC7_6006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_6006_00 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LA0LD_1LA1RF_1RD0LC_0RG---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_6006_01 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LA0LD_1LA1RF_1RD0LC_0RG---_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6006_02 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LC0RD_1RA0LE_1LF1LG_1LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_0RC0LD_1LA0RE_1RF1RG_1RD0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6006_03 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LF1RD_0RG1LA_1RA0RB_0LE1LF_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6006_04 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LF1RD_1RG1LA_1RA0RB_0LE1LF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6006_05 : ~halts (TM_from_str "1RB0RE_1LC1RC_0RE1LD_0LC1LF_1RB0LC_0LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_0LE1RD_0RC1RF_1LB0RC_0RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6006_06 : ~halts (TM_from_str "1RB0RE_1LC1RC_0RG0LD_1LE1LC_1RF1LA_---1RA_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6006_07 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LF1LD_0RE0LB_1LG0RF_1RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_1RF1RD_0LE0RB_1RG0LF_1LA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6006_08 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LF1LD_0RE0LB_1RG0RF_1RA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_1RF1RD_0LE0RB_1LG0LF_1LA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_6006_09 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_1LE0LA_1RB0LE_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6006_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1LA0LF_1LE1RA_1LD1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_---0RD_1RA0RF_1RE1LA_1RD1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6006_11 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1LA0LF_1LE1RA_1LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_---0RD_1RA0RF_1RE1LA_1RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6006_12 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1LA0LF_1RA1RA_1LD1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_---0RD_1RA0RF_1LA1LA_1RD1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6006_13 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1LA0LF_1RA1RA_1LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_---0RD_1RA0RF_1LA1LA_1RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6006_14 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_1RE0LG_0RB1LF_---0RA_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
