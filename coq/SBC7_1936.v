(* SBC7_1936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1936_00 : ~halts (TM_from_str "1RB0LC_0RC1LC_1RD1RD_1LE0RB_1LA0LF_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1LD1LD_1RE0LB_1RA0RF_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1936_01 : ~halts (TM_from_str "1RB0LC_0RC1LC_1RD1RD_1LE0RB_1LA0LF_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1LD1LD_1RE0LB_1RA0RF_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_1936_02 : ~halts (TM_from_str "1RB0LC_0RC1LD_0RD0LD_1LE0RG_0LF---_0LA1LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;0;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1936_03 : ~halts (TM_from_str "1RB0LC_0RC1LD_0RD0RE_1LE1RG_0LF---_0LA0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_1936_04 : ~halts (TM_from_str "1RB0LC_0RC1LD_0RD1RE_1LE0RG_0LF---_0LA0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;0;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1936_05 : ~halts (TM_from_str "1RB0LC_0RC1LD_0RD1RG_0LE0LA_1LF1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_0LD1LG_0RE0RA_1RF1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1936_06 : ~halts (TM_from_str "1RB0LC_0RC1LD_0RD1RG_0LE0LA_1RD1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_0LD1LG_0RE0RA_1LD1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1936_07 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA0RG_1RE0LD_1RF0LA_0RE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1936_08 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RA_0LE1RA_1LF0LE_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LA_0RE1LA_1RF0RE_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101101 d1=001101 d1a=- *)
Lemma sbc7_1936_09 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RE_1LE1LG_0LF0RA_0RG1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LE_1RE1RG_0RF0LA_0LG1RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_1936_10 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LA0LE_1RB1LF_1LG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RA0RE_1LB1RF_1RG0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_1936_11 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LE0LA_1RB0LD_0RA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RE0RA_1LB0RD_0LA1LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_1936_12 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LE0LE_1RB1LF_1LG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RE0RE_1LB1RF_1RG0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1936_13 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LE1LG_0LA0LB_0LC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RE1RG_0RA0RB_0RC0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1936_14 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LE1LG_0LA0LB_1RE0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RE1RG_0RA0RB_1LE0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
