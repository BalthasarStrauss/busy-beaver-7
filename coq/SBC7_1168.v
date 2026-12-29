(* SBC7_1168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1168_00 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_0LA0RF_1RD1LG_0RG1RE_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_0RA0LF_1LD1RG_0LG1LE_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1168_01 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_1RC0RE_1RD1LF_0LG0LC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_1LC0LE_1LD1RF_0RG0RC_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1168_02 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1RD_0LE1RG_1RG0RB_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RF1LD_0RE1LG_1LG0LB_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_1168_03 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_0RA1RF_0RD0LC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_0LA1LF_0LD0RC_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1168_04 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_0RA1RF_0RD0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_0LA1LF_0LD0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1168_05 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_0RA1RF_1LE0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_0LA1LF_1RE0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1168_06 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_1RA1RF_0RD0LC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_1LA1LF_0LD0RC_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1168_07 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_1RA1RF_0RD0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_1LA1LF_0LD0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1168_08 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_1RA1RF_0RD0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_1LA1LF_0LD0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1168_09 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_1RA1RF_1LE0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_1LA1LF_1RE0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1168_10 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RE0RG_1LA0RF_0RD0RD_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LE0LG_1RA0LF_0LD0LD_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1168_11 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RE0RG_1LA0RF_0RD0RF_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LE0LG_1RA0LF_0LD0LF_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1168_12 : ~halts (TM_from_str "1RB0LB_0LC---_1RB1LD_1LE0RE_0LF1RG_1RG1RB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LB1RD_1RE0LE_0RF1LG_1LG1LB_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1168_13 : ~halts (TM_from_str "1RB0LB_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1168_14 : ~halts (TM_from_str "1RB0LB_0LC---_1RD0LD_0RE1RB_1LF1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
