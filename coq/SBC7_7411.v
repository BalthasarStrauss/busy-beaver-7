(* SBC7_7411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7411_00 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LD_0LE0LF_0RF0LG_1RG---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RD_0RE0RF_0LF0RG_1LG---_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7411_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1RE_1LA0RC_0RC1RF_0RD0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7411_02 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1RE_1RE1LF_0RF0RG_1LB0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1LE_1LE1RF_0LF0LG_1RB0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7411_03 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RC1LD_0LE0LF_0RF0LG_1RG---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LC1RD_0RE0RF_0LF0RG_1LG---_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7411_04 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LB_0RB1LA_0RF---_1RG0LA_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7411_05 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LB_0RB1LA_0RF---_1RG0LB_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7411_06 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LB_0RB1LA_0RF---_1RG0LB_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7411_07 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LB_0RB1LA_0RF---_1RG0LD_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7411_08 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LB_0RB1LA_0RF---_1RG0LG_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7411_09 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LE_1RE1LD_1LF0RC_0LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RE_1LE1RD_1RF0LC_0RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7411_10 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LE_1RE1LD_1LF0RC_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RE_1LE1RD_1RF0LC_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7411_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LG_1LE0RE_0LF1RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RG_1RE0LE_0RF1LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7411_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LG_1RE1LD_1LF0RC_0LB0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RG_1LE1RD_1RF0LC_0RB0RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7411_13 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LG_1RE1LD_1LF0RC_1RF0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RG_1LE1RD_1RF0LC_1LF0RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7411_14 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD1LC_1LA0LD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
