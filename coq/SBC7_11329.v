(* SBC7_11329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_11329_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LD0LC_0RE1LB_1RF0LG_0RA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_0RD0RC_0LE1RB_1LF0RG_0LA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11329_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LG0RA_1LE0LG_1LF1LD_1RC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_0RG0LA_1RE0RG_1RF1RD_1LC1RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_11329_02 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LA0RA_1LE0LG_1LF1LD_1RC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1RA0LA_1RE0RG_1RF1RD_1LC1RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=11 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11329_03 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LF0RA_1LB0LG_1LD0RA_0RE---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1RF0LA_1RB0RG_1RD0LA_0LE---_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1;1] [0;0] [0;1] [0;0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11329_04 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_0LE---_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_11329_05 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RE0LD_0LB0RF_0RA1LE_1RF0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_11329_06 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RE0RA_0RC---_0LF0RG_1LG1RF_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LE0LA_0LC---_0RF0LG_1RG1LF_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11329_07 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RE0RA_0RC---_0LF1LC_1LG1RF_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LE0LA_0LC---_0RF1RC_1RG1LF_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_11329_08 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RE0RA_1LE0LG_1LF1LD_1RC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LE0LA_1RE0RG_1RF1RD_1LC1RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11329_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0LD_0LE0RE_1RC0LA_1RE0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11329_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0LD_0LE0RE_1RC0LA_1RG0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11329_11 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LA0RA_1LE0RF_1RC1LA_0RG0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_11329_12 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0RA_1RC1RE_0RD0RB_1LG---_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11329_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0RD_1RE0LB_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11329_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD1LB_1RE1RC_1LG0RA_0LB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD1RB_1LE1LC_1RG0LA_0RB0LD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.
