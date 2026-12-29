(* SBC7_7376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7376_00 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE1LA_1LD0RF_1RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE1RA_1RD0LF_1LE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7376_01 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE1LA_1RF0RE_1LB0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE1RA_1LF0LE_1RB0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7376_02 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE1LA_1RF0RE_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE1RA_1LF0LE_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7376_03 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE1RF_1LB0RD_0LE1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE1LF_1RB0LD_0RE1RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7376_04 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1RF0RE_0RD---_0RB0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7376_05 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1RF0RE_0RD---_1LC0RA_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7376_06 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1RF0RE_0RD---_1LG0RA_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7376_07 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1RF0RE_0RD---_1RB0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7376_08 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1RF0RE_0RD---_1RB0RF_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7376_09 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RC_1RF1RB_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LC_1LF1LB_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7376_10 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RD_1RF1LC_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LD_1LF1RC_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7376_11 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RE_1RF0RB_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LE_1LF0LB_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7376_12 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0LG_1RG1LE_0LF---_1LD0RD_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0RG_1LG1RE_0RF---_1RD0LD_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7376_13 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD0RD_0LE0LG_1RF1LC_0RC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7376_14 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD1LF_---1RE_0RF1RC_1LB0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD1RF_---1LE_0LF1LC_1RB0LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.
