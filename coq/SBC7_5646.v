(* SBC7_5646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5646_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RE0LD_0RE0RB_0LB0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5646_01 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RE0LD_0RE1RA_0LB0RF_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5646_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RE0LD_0RE1RA_0LB0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5646_03 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD0LC_1RE1LB_0RB1RG_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0RD0RC_1LE1RB_0LB1LG_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD0LD_1LE1RA_0RA---_0LG1LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0RD0RD_1RE1LA_0LA---_0RG1RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_05 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD0LD_1LE1RA_0RA---_0LG1RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0RD0RD_1RE1LA_0LA---_0RG1LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5646_06 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD1LC_1RE1RG_1RB0LB_---1RD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_07 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LF0LD_1LE1RA_0RA---_1LG1LF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0RF0RD_1RE1LA_0LA---_1RG1RF_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5646_08 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LF1RD_---0LE_0RF0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0RF1LD_---0RE_0LF0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_09 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RD0LD_0LE1RA_0RC---_0LG1LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0LD0RD_0RE1LA_0LC---_0RG1RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_5646_10 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RD0LD_0LE1RA_0RC---_0LG1RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0LD0RD_0RE1LA_0LC---_0RG1LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_11 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RD0LD_1LE1RA_0RA---_0LG1LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0LD0RD_1RE1LA_0LA---_0RG1RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_12 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RD0LD_1LE1RA_0RA---_0LG1RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0LD0RD_1RE1LA_0LA---_0RG1LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5646_13 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LD0LC_1RE0LB_1LC0RB_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1RD0RC_1LE0RB_1RC0LB_0LG---_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5646_14 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LE0LD_1LE1RA_0RA---_0LG1LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1RE0RD_1RE1LA_0LA---_0RG1RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
