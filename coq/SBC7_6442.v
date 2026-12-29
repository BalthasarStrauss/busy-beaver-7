(* SBC7_6442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6442_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RA_0LE0RE_1LB1LE_0LG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LA_0RE0LE_1RB1RE_0RG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6442_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RA_0LE0RG_1LB1LE_0LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LA_0RE0LG_1RB1RE_0RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6442_02 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1LC_0LE1RA_0RD1LB_0LG1LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_6442_03 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RF_1LE0RG_---0LB_1RG1LB_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6442_04 : ~halts (TM_from_str "1RB0RF_1RC0LG_0LD0LF_1RF1LE_1RD0LC_0RA1LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6442_05 : ~halts (TM_from_str "1RB0RF_1RC0LG_0LD1LG_1RB1LE_0RB1RA_1LC---_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6442_06 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0LA_1LE1LB_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD0RA_1RE1RB_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6442_07 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0LA_1LE1LB_0LF1RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD0RA_1RE1RB_0RF1LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=100110 d1a=- *)
Lemma sbc7_6442_08 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0RA_1RE0LC_0LF---_0LA1LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD0LA_1LE0RC_0RF---_0RA1RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6442_09 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0RB_1LE0RA_0LA0RC_1LA---_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_6442_10 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD1LD_0LE0RA_1LF0RC_1RD0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_6442_11 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0LE_---0RC_1LF0RB_1RA1LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0RE_---0LC_1RF0LB_1LA1RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_6442_12 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RA_1RF1LE_0LF0LB_1LD0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0LA_1LF1RE_0RF0RB_1RD0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6442_13 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_1RF1LE_0LC0RD_1RA0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6442_14 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RC_0LB1LE_1RA0LD_0LA0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LC_0RB1RE_1LA0RD_0RA0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
