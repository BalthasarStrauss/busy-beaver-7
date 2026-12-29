(* SBC7_1950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1950_00 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE1RG_1LF1RF_0RB0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=01 d1a=011 *)
Lemma sbc7_1950_01 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0LA_1RE0LC_1LA0RF_0RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0] [0;1] [0;1] [0;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=01 d1a=011 *)
Lemma sbc7_1950_02 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0LA_1RE0LC_1LA0RF_0RE0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0] [0;1] [0;1] [0;1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_1950_03 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RF_1LE0LG_0LA0RA_1RB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0LF_1RE0RG_0RA0LA_1LB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1950_04 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RG_1LE1LE_1LF0LE_0LA---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0LG_1RE1RE_1RF0RE_0RA---_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1950_05 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RG_1LE1LE_1LF0LE_0LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD0LG_1RE1RE_1RF0RE_0RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1950_06 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1950_07 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_0LE0RG_1RB0LB_0RD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010110 d1a=- *)
Lemma sbc7_1950_08 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD0RA_0LE1LF_0LA1LD_0LG0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1LD0LA_0RE1RF_0RA1RD_0RG0LC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1950_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1LG_1LA0RE_1RF---_0RG0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1950_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1LG_1LA0RE_1RF---_0RG0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1950_11 : ~halts (TM_from_str "1RB0LC_0RC1RE_0RD1RG_0LE0LA_1LF1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_0LD1LG_0RE0RA_1RF1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1950_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_0RD1RG_0LE0LA_1RD1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_0LD1LG_0RE0RA_1LD1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=01111 *)
Lemma sbc7_1950_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LB0LD_1LA0RC_0RF0RG_1RC---_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] [0;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_1950_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LB0LD_1LA1LA_0RF0RG_1RC---_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1] [0;1;1] 15000%N. Qed.
