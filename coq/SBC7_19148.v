(* SBC7_19148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19148_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE0LG_1RF0LG_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19148_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE1LB_1RF0LG_0RA---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19148_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE1LB_1RF0LG_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19148_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE1RD_1RF0LG_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19148_04 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LE1LD_0RE0RG_1RA0LB_1RD---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19148_05 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LF0LD_1LE0LG_1RF1LF_0RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RF0RD_1RE0RG_1LF1RF_0LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19148_06 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LF0LD_1LE1LG_1RF1LF_0RA0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RF0RD_1RE1RG_1LF1RF_0LA0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19148_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD0LB_1LA0RE_1LD---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19148_08 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LA1RD_---1LE_0RG0LB_0RE0RA_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19148_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_1LE1LG_0LF0RA_0RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_1RE1RG_0RF0LA_0LA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19148_10 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE0LD_0LC---_1LA0LA_0LG1LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RE0RD_0RC---_1RA0RA_0RG1RE_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19148_11 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LF1LD_1RE0LC_0LG1RA_0LA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RF1RD_1LE0RC_0RG1LA_0RA0RE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19148_12 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0LC1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19148_13 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0LC1RE_1LB---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19148_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0RE1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
