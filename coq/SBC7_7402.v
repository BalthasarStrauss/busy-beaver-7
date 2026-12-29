(* SBC7_7402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_7402_00 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD0LD_1LF0RE_0RD0RC_1LB1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RD_1LD0RD_1RF0LE_0LD0LC_1RB1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7402_01 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD1LB_0RE0RD_1RA1RF_---0RG_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7402_02 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD1LB_0RE0RD_1RA1RF_---0RG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7402_03 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD1LB_0RE0RD_1RA1RF_---0RG_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7402_04 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD1LB_0RE0RD_1RA1RF_---0RG_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7402_05 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RE_1LA0LB_---1RF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LE_1RA0RB_---1LF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7402_06 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RE_1LA0LB_1LB1RF_0RE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LE_1RA0RB_1RB1LF_0LE0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7402_07 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RE_1LA0LB_1LB1RF_0RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LE_1RA0RB_1RB1LF_0LE0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7402_08 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RE_1LA0LB_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LE_1RA0RB_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7402_09 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RE_1LA0LG_1LB1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LE_1RA0RG_1RB1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7402_10 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RE_1LA0LG_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LE_1RA0RG_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7402_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RG_1LA0LB_---1RF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LG_1RA0RB_---1LF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7402_12 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD---_1RE0LF_0RG0LD_1LA0RD_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD---_1LE0RF_0LG0RD_1RA0LD_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7402_13 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LB_1LE1LB_1RF---_1LA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD1RB_1RE1RB_1LF---_1RA0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7402_14 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LB_1LE1RA_1RF---_1LA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD1RB_1RE1LA_1LF---_1RA0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
