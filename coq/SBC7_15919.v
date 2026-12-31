(* SBC7_15919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15919_00 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0RA---_0LF0LD_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15919_01 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_1LA---_0LA---_0RG0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15919_02 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_1LA1LB_0LA---_1LD0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15919_03 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_1LA1RF_0LA---_1LD0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15919_04 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0LG_1LE1RB_0RB0LF_0LA---_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15919_05 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RB_1LD1RA_0LB0LF_0LA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15919_06 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RG_1LE1RB_0RB0LF_0LA---_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15919_07 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1RF_0LA---_0RF0LG_0RG1LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15919_08 : ~halts (TM_from_str "1RB1LE_0RC0LC_0LD1RG_1LE0RB_0LA1RF_0RB1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15919_09 : ~halts (TM_from_str "1RB1LE_0RC0LC_0RD0RB_1LE1RA_0LF1RG_0LA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15919_10 : ~halts (TM_from_str "1RB1LE_0RC0LC_0RD0RG_1RE1RC_0LF0RB_0LA1LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15919_11 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RD_0LA0RG_0LF1LF_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LD_0RA0LG_0RF1RF_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15919_12 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF0RG_0LB---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF0LG_0RB---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_15919_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF0RG_0LB0LB_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF0LG_0RB0RB_0LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15919_14 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF1RG_0LB---_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF1LG_0RB---_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
