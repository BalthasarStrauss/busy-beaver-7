(* SBC7_7316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7316_00 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF0LD_1LE1RC_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF0RD_1RE1LC_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7316_01 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF1RD_---0RE_0RB0LG_0LA0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF1LD_---0LE_0LB0RG_0RA0LF_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7316_02 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF1RD_---0RE_0RB0LG_0LA1LE_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF1LD_---0LE_0LB0RG_0RA1RE_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7316_03 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF1RD_---0RE_0RB0LG_0LA1RB_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF1LD_---0LE_0LB0RG_0RA1LB_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7316_04 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF1RD_0LG0RE_0RB0LD_0LA1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF1LD_0RG0LE_0LB0RD_0RA1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7316_05 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF1RD_0RE0LC_0RB0LG_0LA1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF1LD_0LE0RC_0LB0RG_0RA1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7316_06 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LF1RD_1LD0RE_0RB0LG_0LA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RF1LD_1RD0LE_0LB0RG_0RA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_7316_07 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RD0RA_1LA0LE_0LD---_1RG1LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0LD0LA_1RA0RE_0RD---_1LG1RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7316_08 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1LF0LB_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1RF0RB_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7316_09 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1LF0RD_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1RF0LD_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7316_10 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1LF1LB_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1RF1RB_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7316_11 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1LF1LE_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1RF1RE_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7316_12 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1LF1LF_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1RF1RF_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7316_13 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1RA0LB_1RA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1LA0RB_1LA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7316_14 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_0LE0LG_1RA1LB_1RA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_0RE0RG_1LA1RB_1LA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
