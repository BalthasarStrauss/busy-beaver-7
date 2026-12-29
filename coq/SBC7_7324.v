(* SBC7_7324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7324_00 : ~halts (TM_from_str "1RB1LB_1LC1LE_0LG1RD_---0RE_0RF0RB_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_0RG1LD_---0LE_0LF0LB_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_7324_01 : ~halts (TM_from_str "1RB1LB_1LC1LE_0LG1RD_---0RE_0RF0RF_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_0RG1LD_---0LE_0LF0LF_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7324_02 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RD0LB_1LF0RE_1RD0LC_1RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_1LD0RB_1RF0LE_1LD0RC_1LG1LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7324_03 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RD0LB_1RF0RE_1RD0LC_1RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1LG1LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7324_04 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RD1LC_1RF1RE_0RG0RD_0LA---_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7324_05 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RF0LD_1LA0RC_---0LC_0RG0LC_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_1LF0RD_1RA0LC_---0RC_0LG0RC_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7324_06 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RC0RD_1LE0RB_0LA1RF_0LG---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LC0LD_1RE0LB_0RA1LF_0RG---_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7324_07 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LD0RD_1RF1LE_0LF1RA_0RB0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RD0LD_1LF1RE_0RF1LA_0LB0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7324_08 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7324_09 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7324_10 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LF1RD_---0RE_0RB1RB_0LA0LC_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RF1LD_---0LE_0LB1LB_0RA0RC_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7324_11 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LF1RD_---0RE_0RB1RB_0LA0LC_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RF1LD_---0LE_0LB1LB_0RA0RC_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7324_12 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LF1RD_---0RE_0RB1RG_0LA0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RF1LD_---0LE_0LB1LG_0RA0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_7324_13 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LG0LD_0RE---_0LF0RG_1LA0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RG0RD_0LE---_0RF0LG_1RA0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7324_14 : ~halts (TM_from_str "1RB1LB_1LC1LG_0RF0LD_0LE0RB_1RC1LA_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0LF0RD_0RE0LB_1LC1RA_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
