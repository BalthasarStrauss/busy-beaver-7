(* SBC7_2415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2415_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RF_1LE0LD_0LA1LA_1RB1RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LF_1RE0RD_0RA1RA_1LB1LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2415_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RF_1LE0LD_0LA1LA_1RB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LF_1RE0RD_0RA1RA_1LB1LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2415_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RF_1RE0LD_1LE0RA_1RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2415_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RF_1RE0LD_1LE0RA_1RB1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2415_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RF_1RE1LE_---0LF_0RC1LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LF_1LE1RE_---0RF_0LC1RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_2415_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RG_1LA1LE_0RB0LF_1LC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LG_1RA1RE_0LB0RF_1RC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_2415_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RG_1LA1LE_0RC0LF_1LC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LG_1RA1RE_0LC0RF_1RC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2415_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LB_1RF0LE_1LD1RC_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2415_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LB_1RF0LE_1LD1RE_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2415_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LB_1RF1LE_0RA0LC_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2415_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LB_1RF1LE_0RA1LE_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2415_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LB_1RF1LE_0RE0LC_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2415_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LC_1RE0LA_1LD0RF_1RD1RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_2415_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LD_0LE1LE_1LA0LF_1LE---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RD_0RE1RE_1RA0RF_1RE---_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2415_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LE_0RF0LC_0RE1RD_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
