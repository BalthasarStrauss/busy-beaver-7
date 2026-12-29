(* SBC7_1771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1771_00 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LE_0RE1RC_1LF0RD_1LA0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RA_1LD1RE_0LE1LC_1RF0LD_1RA0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1771_01 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1RG_0RE0LF_0RF0RD_1LB1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1771_02 : ~halts (TM_from_str "1RB0LC_0LA1LB_0LD0LG_1RE1LF_0RF0LB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RB_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_1771_03 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD---_1RE0RF_1RF0LG_1LE1RD_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_1771_04 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0LE_1RE0RF_1RF1LA_1RG1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_1771_05 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0LG_1RE0RF_1RF---_1RG1RD_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1771_06 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD1LG_0RE---_0RF0RD_1LB1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1771_07 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD1LG_0RE---_0RF0RD_1LG1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1771_08 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD1LG_0RE---_0RF0RD_1RA1RC_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1771_09 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD1LG_0RE---_0RF0RD_1RA1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1771_10 : ~halts (TM_from_str "1RB0LC_0LA1LC_1RD0RG_1LE1RA_0LF0LE_1LC---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RC_1LD0LG_1RE1LA_0RF0RE_1RC---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1771_11 : ~halts (TM_from_str "1RB0LC_0LA1LC_1RD0RG_1LE1RA_1LF0LE_1LC---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RC_1LD0LG_1RE1LA_1RF0RE_1RC---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1771_12 : ~halts (TM_from_str "1RB0LC_0LA1LC_1RD0RG_1LE1RA_1LF0LE_1RG---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RC_1LD0LG_1RE1LA_1RF0RE_1LG---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_1771_13 : ~halts (TM_from_str "1RB0LC_0LA1LD_0LD0RF_1LE1LA_1RC0LA_0RG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_0RD0LF_1RE1RA_1LC0RA_0LG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_1771_14 : ~halts (TM_from_str "1RB0LC_0LA1LD_0LD0RF_1LE1LA_1RC0LA_0RG1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_0RD0LF_1RE1RA_1LC0RA_0LG1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
