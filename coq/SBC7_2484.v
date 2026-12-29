(* SBC7_2484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_00 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RB1RD_0RE1LF_1LF1RC_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_01 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RB1RD_0RE1LG_1LF1RC_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_2484_02 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_03 : ~halts (TM_from_str "1RB0LD_0LC0LG_---1RD_0RE1RF_1LF1RA_0LA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2484_04 : ~halts (TM_from_str "1RB0LD_0LC0LG_0RD1LB_1LE0RG_0LF---_1RF0LA_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_0LD1RB_1RE0LG_0RF---_1LF0RA_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2484_05 : ~halts (TM_from_str "1RB0LD_0LC0LG_0RD1LB_1LE0RG_0LF---_1RF0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_0LD1RB_1RE0LG_0RF---_1LF0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_06 : ~halts (TM_from_str "1RB0LD_0LC0LG_0RE1RD_0RE1RF_1LF1RA_0LA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_07 : ~halts (TM_from_str "1RB0LD_0LC0LG_0RG1RD_0RE1RF_1LF1RA_0LA---_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_08 : ~halts (TM_from_str "1RB0LD_0LC0LG_0RG1RD_0RE1RF_1LF1RA_0LA---_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_09 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RB1RD_0RE1LF_1LF1RC_0LA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_10 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RB1RD_0RE1LG_1LF1RC_0RD---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2484_11 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RD1LB_0RE0LA_1LB1RF_0RG---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2484_12 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RE1LD_1LB0RF_0RD1LA_1RD1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LE1RD_1RB0LF_0LD1RA_1LD1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2484_13 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RF0LD_0RE1LC_1RA0RB_1RE1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2484_14 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RF0LD_1LE0RC_1LC0LB_1LA0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LF0RD_1RE0LC_1RC0RB_1RA0LF_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
