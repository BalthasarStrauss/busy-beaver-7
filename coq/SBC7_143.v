(* SBC7_143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_143_00 : ~halts (TM_from_str "1RB0LB_0LC1RB_1LG1LD_1RC0RE_1RA1RF_0RD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1RG1RD_1LC0LE_1LA1LF_0LD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_143_01 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA1RC_0LD0RE_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0000 d1=0100 d1a=1 *)
Lemma sbc7_143_02 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LD1LB_1RC0LA_0RF0RE_1RD0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;0;0] [0;1;0;0] [0;1;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_1LB0LG_0RF0LA_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_1RB0RG_0LF0RA_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_04 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RE1LD_1LB0RB_0RD1LG_0LE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LE1RD_1RB0LB_0LD1RG_0RE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_143_05 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LG1LD_1RE1LD_1LA0RF_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RG1RD_1LE1RD_1RA0LF_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_06 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RF1RB_1LB1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LF1LB_1RB1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1LE_0RF---_1LB0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1RE_0LF---_1RB0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_09 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1LE_0RF---_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1RE_0LF---_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_143_10 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1LF_0RD0LF_1RE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1RF_0LD0RF_1LE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_143_11 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF0LD_1LE0RC_1LC1LB_0RA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LF0RD_1RE0LC_1RC1RB_0LA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_143_12 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG1LD_0LE---_1LF1LF_1LB0RB_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG1RD_0RE---_1RF1RF_1RB0LB_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_143_13 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RF_1LE0RE_0LA1LB_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_143_14 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0LE_1LE1RC_0LF1RG_1RC1LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0LD0RE_1RE1LC_0RF1LG_1LC1RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
