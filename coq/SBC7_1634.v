(* SBC7_1634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1634_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF0RD_---0LE_0LC1RA_0RG1RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF0LD_---0RE_0RC1LA_0LG1LG_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1634_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF0RD_---0LE_0LC1RF_0RG1RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF0LD_---0RE_0RC1LF_0LG1LG_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1634_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF1RD_---0LE_1RA0LC_1RG0LB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF1LD_---0RE_1LA0RC_1LG0RB_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1634_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LG0RD_1LA1LE_1RC---_0RC0RC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RG0LD_1RA1RE_1LC---_0LC0LC_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1634_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RA1LD_1RE1RG_0RF1RE_1LG0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1634_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB0LD_1LE0RA_1LF---_0RA0LG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB0RD_1RE0LA_1RF---_0LA0RG_1RF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1634_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB0LD_1LE0RA_1LF1RG_0RA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB0RD_1RE0LA_1RF1LG_0LA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1634_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB0LD_1LE0RC_1LF---_0RA0LG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB0RD_1RE0LC_1RF---_0LA0RG_1RF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1634_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB0LD_1LE0RC_1LF1RG_0RA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB0RD_1RE0LC_1RF1LG_0LA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1634_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB0LD_1LE1LG_1LF1RF_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB0RD_1RE1RG_1RF1LF_0LA0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_1634_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC0LD_1LE0RF_0LC1LC_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1634_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1RD_1RA1LE_0RF0LD_1RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_1634_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LB_---1RE_0RA1RF_1LG1RD_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1634_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LB_0RA0LE_1RG1LA_1RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1634_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LC_1RE1LA_0RD1RB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
