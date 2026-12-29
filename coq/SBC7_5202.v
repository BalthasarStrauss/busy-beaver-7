(* SBC7_5202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5202_00 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LD_0LE1LD_1RE1RF_1RB0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5202_01 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1RD_0RE0LF_1LF0LA_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_---1LD_0LE0RF_1RF0RA_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5202_02 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LA1LB_---0LE_1LF0RF_0RG0LC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RA1RB_---0RE_1RF0LF_0LG0RC_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5202_03 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LB0LB_1RF0RE_1RD---_1LG0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RB0RB_1LF0LE_1LD---_1RG0LA_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5202_04 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LF1LD_0LE0RF_1LB1LC_1RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RF1RD_0RE0LF_1RB1RC_1LA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5202_05 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LF1LD_0LE0RG_1RF1LC_1RB0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RF1RD_0RE0LG_1LF1RC_1LB0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5202_06 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LG0RB_0LC1LE_0RF---_1LC0RC_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RG0LB_0RC1RE_0LF---_1RC0LC_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5202_07 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LG1LD_0LE0RF_1LB1LC_1RA---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RG1RD_0RE0LF_1RB1RC_1LA---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5202_08 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LG1LD_0LE0RF_1RA1LC_1RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RG1RD_0RE0LF_1LA1RC_1LG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5202_09 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RB1LD_0LE0RF_1LF1LG_1RA0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0LB1RD_0RE0LF_1RF1RG_1LA0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5202_10 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RF1LD_0LE0RF_1LF1LG_1RA0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0LF1RD_0RE0LF_1RF1RG_1LA0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5202_11 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RG1LA_0RF1LE_1RF0LB_1RA0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5202_12 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RG1LA_0RF1LE_1RF0LB_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5202_13 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RG1LA_0RF1LE_1RF0LB_1RA1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5202_14 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RG1LA_0RF1LE_1RF0LB_1RA1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.
