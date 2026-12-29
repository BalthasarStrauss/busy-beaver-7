(* SBC7_7723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7723_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_1RE1LD_1RF1RB_1RA---_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7723_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_1RE1LD_1RF1RB_1RA---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7723_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA0LD_1LA1RF_1RD---_0RC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_7723_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA0LD_1LA1RF_1RD0RG_0RC0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_7723_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA0LD_1LA1RF_1RD1RG_0RC0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7723_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB1LG_0RF0LC_1LB0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB1RG_0LF0RC_1RB0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7723_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB1LG_0RF0LC_1LF0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB1RG_0LF0RC_1RF0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_7723_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RC1LD_1RF0LB_1RB0LD_0RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LC1RD_1LF0RB_1LB0RD_0LG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7723_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD---_1LF0LE_0LG1LD_0LB0RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD---_1RF0RE_0RG1RD_0RB0LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7723_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD---_1LF0LE_0LG1LD_0LB0RF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD---_1RF0RE_0RG1RD_0RB0LF_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7723_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RG_1RE1LD_1RF1RB_1RA---_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_7723_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0LG_1LB0RD_1RD0RB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE0RG_1RB0LD_1LD0LB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_7723_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0LG_1LB0RD_1RD0RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE0RG_1RB0LD_1LD0LF_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7723_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0RG_0LB0LE_0RD0LF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE0LG_0RB0RE_0LD0RF_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7723_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0RG_0LB0LE_0RD0LF_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE0LG_0RB0RE_0LD0RF_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
