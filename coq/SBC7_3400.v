(* SBC7_3400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3400_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD1RD_1RG1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3400_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD1RD_1RG1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3400_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RE_0RC0LC_1LA---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3400_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA1LF_1LD0LC_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3400_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA1LF_1LD0LE_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3400_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA1LF_1LD1RD_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3400_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LE1LA_0RF1LC_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RE1RA_0LF1RC_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3400_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LE1LA_1RB1LC_0LA0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RE1RA_1LB1RC_0RA0LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3400_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_1RD1LA_0RF1LC_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_1LD1RA_0LF1RC_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3400_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_0LA0LD_1LF1LC_0RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_0RA0RD_1RF1RC_0LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3400_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_0LA0LD_1LF1LC_1RE---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_0RA0RD_1RF1RC_1LE---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3400_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_0LA0LD_1RF1LC_1RB---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_0RA0RD_1LF1RC_1LB---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3400_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_1LA---_1LF0RG_0LA1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_1RA---_1RF0LG_0RA1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3400_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RG_1LA0LD_1LF---_1LC1RD_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LG_1RA0RD_1RF---_1RC1LD_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_3400_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LC_1LA0LC_1LF0RA_0LD---_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RC_1RA0RC_1RF0LA_0RD---_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
