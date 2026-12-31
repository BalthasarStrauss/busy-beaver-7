(* SBC7_16447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LA1LE_0RA0LB_0LG---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1RA1RE_0LA0RB_0RG---_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1RB1LE_0RA0LB_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1LB1RE_0LA0RB_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1RB1LE_0RA0LB_0LG---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1LB1RE_0LA0RB_0RG---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1RB1LE_0RA0LB_0LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1LB1RE_0LA0RB_0RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16447_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1RB1LF_1LB0RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1LB1RF_1RB0LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16447_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LD_1LA1LG_0RA0RA_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RD_1RA1RG_0LA0LA_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LD_1LA1RG_0RA0RA_0LE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RD_1RA1LG_0LA0LA_0RE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16447_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LE0LD_1LA0LG_0RA0RF_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RE0RD_1RA0RG_0LA0LF_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16447_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA0LG_0RA0RF_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA0RG_0LA0LF_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA0LD_1LB0RA_0LE0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA0RD_1RB0LA_0RE0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16447_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1RE_0RA0RG_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1LE_0LA0LG_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16447_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RA0LD_0LC1LD_1RF0RG_0RB0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16447_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RA1RD_1RC1LE_0RG0LD_---0LE_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16447_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB0LD_1LA1LG_0RA0RC_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LB0RD_1RA1RG_0LA0LC_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16447_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB0RD_0RG1LB_1RF0RB_1RD0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
