(* SBC7_4848.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4848) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4848_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_1RB1RB_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_1LB1LB_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4848_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LD_1LE1RF_1RA0RG_0RC0RE_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4848_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LD_1LE1RF_1RA1LC_0RC0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4848_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LF0LD_0RE1RD_0LB0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4848_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4848_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RD0LD_1LE1RG_1RA1LF_0LD0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4848_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RE1LD_1RC0LB_1RA1LE_0RD0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4848_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF0LD_1LE0RA_1LC0LG_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LF0RD_1RE0LA_1RC0RG_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4848_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF0LD_1LE0RC_1LC0LG_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LF0RD_1RE0LC_1RC0RG_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4848_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF0LD_1LE1RF_1LC0LG_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LF0RD_1RE1LF_1RC0RG_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4848_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LA0LD_1LE1LC_1RC0RG_1RE1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4848_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE0LG_0LF0LB_0RA0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE0RG_0RF0RB_0LA0LA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4848_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4848_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4848_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
