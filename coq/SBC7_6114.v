(* SBC7_6114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6114_00 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LF_0RA---_0LC1LE_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RF_0LA---_0RC1RE_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6114_01 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LF_0RD0LA_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RF_0LD0RA_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6114_02 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RF0LD_0RE1LA_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6114_03 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RF1LD_1LE0RE_0LC1RF_0RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LF1RD_1RE0LE_0RC1LF_0LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6114_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LG0RD_0LE1LB_1RF---_1LB1RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6114_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LG0RD_1LE1LB_0RA---_1LB1RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6114_06 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LG0RD_1LE1LB_1RD---_1LB1RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6114_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6114_08 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE0LG_1LA1LB_1LA0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1RC_0RE0RG_1RA1RB_1RA0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6114_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE0RC_1LA1LG_1LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1RC_0RE0LC_1RA1RG_1RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6114_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE1LD_1LA1LG_1LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1RC_0RE1RD_1RA1RG_1RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_6114_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE1LG_1LA1LB_1LA0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1RC_0RE1RG_1RA1RB_1RA0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6114_12 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0LD_0LE---_1RF1LB_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE0RD_0RE---_1LF1RB_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_6114_13 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE1RD_1LD0LB_0LF0RD_1RA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;0;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6114_14 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LG0LD_0LE---_1LF1LB_0RG1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RG0RD_0RE---_1RF1RB_0LG1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
