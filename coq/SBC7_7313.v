(* SBC7_7313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7313_00 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_---1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_---1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7313_01 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_---1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_---1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7313_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_---1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_---1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7313_03 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_0LE0LG_1LF1LF_0RF1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_0RE0RG_1RF1RF_0LF1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7313_04 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_0LE0LG_1RA1RF_1RB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_0RE0RG_1LA1LF_1LB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7313_05 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LF0LD_1LA0RC_1LD0RG_0LE---_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RF0RD_1RA0LC_1RD0LG_0RE---_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_7313_06 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_0LE0LB_0RF0RD_1RA---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7313_07 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1RA0LB_0RF0RD_1RA---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7313_08 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1RA0LF_0RD0RD_1LC---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_7313_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1RA1LD_1RF0LB_1RB0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7313_10 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_0LB0LF_1RA0RD_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_0RB0RF_1LA0LD_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7313_11 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1LA1LC_1RF0LA_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1RA1RC_1LF0RA_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7313_12 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1LA1LC_1RF0LA_---0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1RA1RC_1LF0RA_---0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7313_13 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1LA1LC_1RF0LA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1RA1RC_1LF0RA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7313_14 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1LA1LC_1RF0LC_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LB0RD_1RA1RC_1LF0RC_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
