(* SBC7_7378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7378_00 : ~halts (TM_from_str "1RB1LC_0LA0LC_1RD0LG_1RF0RE_0RD---_1LG0RA_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7378_01 : ~halts (TM_from_str "1RB1LC_0LA0LC_1RD0LG_1RF0RE_0RD---_1RB0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7378_02 : ~halts (TM_from_str "1RB1LC_0LA0LC_1RD0LG_1RF0RE_0RD---_1RB0RF_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7378_03 : ~halts (TM_from_str "1RB1LC_0LA0LD_0LD0RA_1LE1RF_1RC0LD_0RG---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7378_04 : ~halts (TM_from_str "1RB1LC_0LA0LD_0LD0RA_1LE1RF_1RC0RA_0RG---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7378_05 : ~halts (TM_from_str "1RB1LC_0LA0LD_0LD0RA_1LE1RF_1RC1RA_0RG---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7378_06 : ~halts (TM_from_str "1RB1LC_0LA0LD_0LD0RA_1LE1RF_1RE0RA_0RG---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7378_07 : ~halts (TM_from_str "1RB1LC_0LA0LD_0RB1LA_1RE1LB_1RF---_0RG0RA_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;0;1] [1;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7378_08 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE1RF_1RF1LG_0RC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE1LF_1LF1RG_0LC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7378_09 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RB---_1RF0RE_1RD0LG_0LG0RE_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1LB---_1LF0LE_1LD0RG_0RG0LE_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_7378_10 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RB1RF_1RE1LE_0RC1LB_0RG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1LB1LF_1LE1RE_0LC1RB_0LG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_7378_11 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RC1RD_0RE1LG_1RF1RD_1RB0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_7378_12 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RC1RD_0RE1LG_1RF1RD_1RB0RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7378_13 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RD0RE_0LB1LE_1LD1RF_1RG0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1LD0LE_0RB1RE_1RD1LF_1LG0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7378_14 : ~halts (TM_from_str "1RB1LC_0LA0LE_0LD1LB_0RE0LB_1RF---_0RG1RF_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0RD1RB_0LE0RB_1LF---_0LG1LF_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
