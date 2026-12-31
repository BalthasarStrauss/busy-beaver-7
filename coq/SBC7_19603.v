(* SBC7_19603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19603_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE0RA_0RB0RG_1RF0LF_0RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19603_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE1LD_0RD0LB_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19603_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE1RA_0RB0RD_1RF0LF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19603_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RG1LD_1LA0LA_---0RF_1LA0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_0LG1RD_1RA0RA_---0LF_1RA0LG_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19603_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RG1LD_1LA0LA_---1RF_1RE0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_0LG1RD_1RA0RA_---1LF_1LE0RG_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19603_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA0RA_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA0LA_1RG---_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19603_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_1LB0RA_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_1RB0LA_1RG---_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19603_07 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_0LE1LG_0RA0RF_1RB---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_0RE1RG_0LA0LF_1LB---_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19603_08 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_0LE1LG_0RA0RF_1RB---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_0RE1RG_0LA0LF_1LB---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19603_09 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_0LE1LG_0RA0RF_1RB---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_0RE1RG_0LA0LF_1LB---_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19603_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_0LE1LG_0RA0RF_1RB---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_0RE1RG_0LA0LF_1LB---_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19603_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_0LE1LG_0RA1RF_0LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_0RE1RG_0LA1LF_0RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19603_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_1LA0LE_0LG0RF_1RA---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_1RA0RE_0RG0LF_1LA---_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19603_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_1LA0LE_1LG0RF_1RA---_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_1RA0RE_1RG0LF_1LA---_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19603_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1RA_0RG0LE_0LF1LB_1RD0LA_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
