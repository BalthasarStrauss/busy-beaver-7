(* SBC7_10411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10411_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE0RD_0RB1RC_0RF0LA_1LC---_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10411_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_0LB0LB_1RA0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10411_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_0LB0LB_1RA0RA_0RD0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10411_03 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LF0RD_---0LE_0LC0RA_1RG1LB_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0RF0LD_---0RE_0RC0LA_1LG1RB_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10411_04 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LF1RD_---0RE_0RB0RB_0LA0LC_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0RF1LD_---0LE_0LB0LB_0RA0RC_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10411_05 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LF1RD_---0RE_0RB0RG_0LA0LC_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0RF1LD_---0LE_0LB0LG_0RA0RC_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1111 *)
Lemma sbc7_10411_06 : ~halts (TM_from_str "1RB1LG_1LC1RG_0RA1LD_1LE---_1LF0RC_0RA0LC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0LA1RD_1RE---_1RF0LC_0LA0RC_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_10411_07 : ~halts (TM_from_str "1RB1LG_1LC1RG_0RA1LD_1LE---_1LF1LE_0RA0LC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0LA1RD_1RE---_1RF1RE_0LA0RC_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10411_08 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LD0RD_1RE0LB_0LA0RF_1RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_1RD0LD_1LE0RB_0RA0LF_1LC1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10411_09 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LF1RD_0LA0RE_0RC0RB_0LD0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_1RF1LD_0RA0LE_0LC0LB_0RD0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10411_10 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD0LB_0RE0RD_1RF0RB_0LA0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10411_11 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD0LB_0RE0RD_1RF0RB_0LA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10411_12 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10411_13 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1RD_1RE0RF_1RF0RA_1LE0RC_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10411_14 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0LC_0LA0RE_0RF0RG_1LC1RD_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0RC_0RA0LE_0LF0LG_1RC1LD_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.
