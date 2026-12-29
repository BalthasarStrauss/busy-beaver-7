(* SBC7_4117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4117_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE1LD_0RE0RE_1RA0LB_1RD0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4117_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_0LE0RG_1LC0RF_1RG---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4117_02 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_0LE0RG_1LC0RF_1RG---_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4117_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_0LE0RG_1LC0RF_1RG---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4117_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RF0LD_0LE0LC_1LB1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_0LF0RD_0RE0RC_1RB1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4117_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA0RD_1RE0LD_0RC---_1LG1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA0LD_1LE0RD_0LC---_1RG1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4117_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA1LD_0LE0LD_1LC0LE_0RC0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA1RD_0RE0RD_1RC0RE_0LC0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4117_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA1LD_0LE0LD_1LC0LE_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA1RD_0RE0RD_1RC0RE_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4117_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LB0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RB0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4117_09 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD0LC_1RE0LB_1LC0RB_1RG0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD0RC_1LE0RB_1RC0LB_1LG0LD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4117_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD0LC_1RE1LC_0LA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4117_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4117_12 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LF0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RF0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4117_13 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LF0LD_0LE0LC_1LC1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RF0RD_0RE0RC_1RC1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4117_14 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LG0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RG0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
