(* SBC7_2185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_2185_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0RE_0RG1LE_1RF---_0RD0RD_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2185_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0RE_1RA1RC_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2185_02 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0RE_1RA1RC_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_2185_03 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1LC_0LC0LE_1RE0RF_0RG---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1RC_0RC0RE_1LE0LF_0LG---_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2185_04 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LB1LE_1RD0RF_1RA1RG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RB1RE_1LD0LF_1LA1LG_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2185_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LB1LE_1RD0RF_1RA1RG_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RB1RE_1LD0LF_1LA1LG_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2185_06 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LB1LE_1RD0RF_1RA1RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RB1RE_1LD0LF_1LA1LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2185_07 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LB1LE_1RD0RF_1RA1RG_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RB1RE_1LD0LF_1LA1LG_1RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2185_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LE1RF_1LB0LE_0LF0RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RE1LF_1RB0RE_0RF0LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2185_09 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LE1RF_1LB0LE_1LG0RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RE1LF_1RB0RE_1RG0LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2185_10 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RB---_0LG0RE_1LF1RE_0LB1RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0LB---_0RG0LE_1RF1LE_0RB1LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2185_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RD1LG_1LC1RE_---0RF_1LD1RF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0LD1RG_1RC1LE_---0LF_1RD1LF_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2185_12 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0RD_1LG1RE_---1RF_0RA1RD_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2185_13 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA1RE_1RF1RE_0LA0RD_1RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2185_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_1RE1LD_1RG1RF_0RA0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
