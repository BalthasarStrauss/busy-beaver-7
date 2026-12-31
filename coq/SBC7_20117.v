(* SBC7_20117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20117_00 : ~halts (TM_from_str "1RB1RC_1LC1LB_0LF1RD_0RG0RE_1LC0RA_1RF1LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [1] [1;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_20117_01 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RD0LB_1LD0RE_1RF1RG_---0LE_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_20117_02 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RD0LB_1LD0RE_1RF1RG_---0RD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20117_03 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RD0LB_1LF0RE_1RA1RC_0RC1LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0000 d1a=001 *)
Lemma sbc7_20117_04 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LD0LC_1RE1LB_0RF1RA_1RE0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RD0RC_1LE1RB_0LF1LA_1LE0LG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;1] [0] [1;1;0;0] [0;0;0;0] [0;1;0;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20117_05 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LD0LD_1LA1LG_0RC0RF_0RA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RD0RD_1RA1RG_0LC0LF_0LA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;0;0] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_20117_06 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LD1RD_0RA1LB_0LF0RA_1LA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RD1LD_0LA1RB_0RF0LA_1RA1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [1;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20117_07 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LC_1RE1RG_0LB1RF_0LC0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20117_08 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LC_1RE1RG_0LB1RF_1LA0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20117_09 : ~halts (TM_from_str "1RB1RC_1LC1LE_1LA0LD_1LA1LG_0RC0RF_0RA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1RA0RD_1RA1RG_0LC0LF_0LA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;0;0] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_20117_10 : ~halts (TM_from_str "1RB1RC_1LC1LE_1LF1LD_0LE0RG_1LB0RF_1RA1RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1RF1RD_0RE0LG_1RB0LF_1LA1LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_20117_11 : ~halts (TM_from_str "1RB1RC_1LC1LF_---1LD_1LE0RC_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_---1RD_1RE0LC_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_20117_12 : ~halts (TM_from_str "1RB1RC_1LC1LF_---1LD_1LE1LE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_---1RD_1RE1RE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_20117_13 : ~halts (TM_from_str "1RB1RC_1LC1LF_---1LD_1RC1LE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_---1RD_1LC1RE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20117_14 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_0LE1RD_0LG1RF_1LB0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_0RE1LD_0RG1LF_1RB0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
