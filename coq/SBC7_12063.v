(* SBC7_12063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12063_00 : ~halts (TM_from_str "1RB1RF_1LC1LA_---0LD_1LE1LE_1LA1LG_0LB0RA_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_---0RD_1RE1RE_1RA1RG_0RB0LA_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12063_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_---0LD_1RE0LE_0LA1LC_1RA1RG_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12063_02 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LC0LD_1LE0LG_1LA1LC_0LB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RC0RD_1RE0RG_1RA1RC_0RB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12063_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LC0LD_1LE1LG_1LA1LC_0LB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RC0RD_1RE1RG_1RA1RC_0RB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_12063_04 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD0LB_0RE1RG_0RA---_1RG0RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12063_05 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD0RD_1RF1LE_0LF1LG_0RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RD0LD_1LF1RE_0RF1RG_0LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12063_06 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD0RD_1RG1LE_0LF1RF_0RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RD0LD_1LG1RE_0RF1LF_0LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12063_07 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD1LC_1RE1LC_0RA0LD_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12063_08 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LE0LD_1LE1LG_1RF1LF_0RD0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RE0RD_1RE1RG_1LF1RF_0LD0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12063_09 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LE0RD_0RA0LB_1RD1LC_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12063_10 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LE0RD_0RA0LB_1RD1RB_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12063_11 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LG0LD_1LE0RA_1LA1LC_0LB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RG0RD_1RE0LA_1RA1RC_0RB0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12063_12 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LG0LD_1LE1LE_1LA1LC_0LB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RG0RD_1RE1RE_1RA1RC_0RB0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12063_13 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LG0RD_0RA1RE_0LB---_0RC0LG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12063_14 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RB1RD_---0RE_1RC1LG_0RA0LE_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
