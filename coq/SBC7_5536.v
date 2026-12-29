(* SBC7_5536.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5536) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5536_00 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RA0LB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5536_01 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RA0LB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5536_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RA1LD_1LB0LA_---1RF_0RG1RC_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5536_03 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE1RF_1RD---_0RG0RA_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5536_04 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LE0RD_1LB0RG_1RD0RD_0LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5536_05 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LE0RD_1LB0RG_1RD1RB_0LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5536_06 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD0RB_0RE0LF_1RA1LE_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RD0LB_0LE0RF_1LA1RE_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5536_07 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD0RB_0RE0LF_1RA1LE_1LG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RD0LB_0LE0RF_1LA1RE_1RG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5536_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1LD_0RE0LF_1RA1LE_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RD1RD_0LE0RF_1LA1RE_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5536_09 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1LD_0RE0LF_1RA1LE_1LG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RD1RD_0LE0RF_1LA1RE_1RG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5536_10 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0LE_1LD1RB_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5536_11 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0LE_1LD1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5536_12 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LE0RD_1LB0RG_1RF0LC_0LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_5536_13 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5536_14 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RA1LD_0LE0RB_1LB1RG_0RD0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
