(* SBC7_1631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1631_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_0RF0LE_1LE0LC_1RE1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_0LF0RE_1RE0RC_1LE1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1631_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_0RG0LE_---0LC_1RG0LF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_0LG0RE_---0RC_1LG0RF_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1631_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_0RG0LE_---0LC_1RG1LD_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_0LG0RE_---0RC_1LG1RD_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1631_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_1LA0LE_---0LD_1RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_1RA0RE_---0RD_1LG0LA_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1631_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_1LG0LE_0RC0LC_0RD0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_1RG0RE_0LC0RC_0LD0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1631_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_1LG0LE_0RC0LC_0RD0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_1RG0RE_0LC0RC_0LD0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1631_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF0LB_1RA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF0RB_1LA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF0LB_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF0RB_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF0RD_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF0LD_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF1LB_1RA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF1RB_1LA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF1LB_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF1RB_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF1LE_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF1RE_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1LF1LF_1RA1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1RF1RF_1LA1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1631_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1RA1LB_1RA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1LA1RB_1LA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1631_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LC_0LE0LG_1RA1LE_1RA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RC_0RE0RG_1LA1RE_1LA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
