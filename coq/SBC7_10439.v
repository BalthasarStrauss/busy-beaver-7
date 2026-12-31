(* SBC7_10439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_10439_00 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0RB_1LE0RA_0LA1LF_---0RD_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10439_01 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0RE_1LE0RA_0LA0LF_---1LB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10439_02 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD1RB_1LE0RA_0LA0LF_---1LB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10439_03 : ~halts (TM_from_str "1RB1LG_1RC1LA_0LD0RF_1LB0RE_0RC---_1LD1RC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RA_0RD0LF_1RB0LE_0LC---_1RD1LC_0RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10439_04 : ~halts (TM_from_str "1RB1LG_1RC1LA_0LD0RF_1LB0RE_0RC---_1LD1RC_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RA_0RD0LF_1RB0LE_0LC---_1RD1LC_0RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_10439_05 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RF_1LC0LE_1LF---_1RG0LD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_10439_06 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RE_1LB1LC_1RD0RF_---1RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LE_1RB1RC_1LD0LF_---1LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10439_07 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RE_1LB1LC_1RD0RF_---1RC_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LE_1RB1RC_1LD0LF_---1LC_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10439_08 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RD_1RE0RC_1RF0LA_0LE---_1LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10439_09 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RD_1RE0RC_1RF0LA_0LE---_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10439_10 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0LD_1LE0RB_1LF0LE_0LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RB_1LD0RD_1RE0LB_1RF0RE_0RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10439_11 : ~halts (TM_from_str "1RB1LG_1RC1LC_0RD0RG_0LE---_1LF0LE_0LA0LA_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RC_0LD0LG_0RE---_1RF0RE_0RA0RA_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10439_12 : ~halts (TM_from_str "1RB1LG_1RC1LC_0RD0RG_1LE---_1LF0LE_0LA0LA_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RC_0LD0LG_1RE---_1RF0RE_0RA0RA_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_10439_13 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0LA_0LF0RE_0RC1RE_0LA1LB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_10439_14 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0LA_0LF0RE_0RC1RE_1LE1LB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
