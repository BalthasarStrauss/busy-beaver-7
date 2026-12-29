(* SBC7_3938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3938_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RD_0LE0RA_---1LF_1LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LD_0RE0LA_---1RF_1RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3938_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RG_0LE0LA_1LF1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LG_0RE0RA_1RF1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3938_02 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RG_0LE0LA_1RD1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LG_0RE0RA_1LD1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3938_03 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RE_1RE1LC_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3938_04 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD1RG_1RE0LA_1LA0RB_1RB0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3938_05 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD1RG_1RE0LD_1LA0RB_1RB0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000111 d1=000110 d1a=- *)
Lemma sbc7_3938_06 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RA_0LE---_1LA0LC_1RG1LG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;1] [0;0;0;1;1;0] [0;1;0;1;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_3938_07 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RG_0LE1RD_1LA0LD_1LC---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LG_0RE1LD_1RA0RD_1RC---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] [0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100000 d1=100010 d1a=10001 *)
Lemma sbc7_3938_08 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RG_0LE1RD_1LA0LD_1LC---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LG_0RE1LD_1RA0RD_1RC---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3938_09 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD---_0RE0RB_1LA0RC_1RE0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_3938_10 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0RB_1LD0RE_0LG1LA_0LE0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3938_11 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3938_12 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3938_13 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RE_1RE1RF_0RF---_1LG1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_3938_14 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0LA_1LE0LA_1RE1RF_1LD0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
