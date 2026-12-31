(* SBC7_17564.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17564) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17564_00 : ~halts (TM_from_str "1RB---_0LB1RC_0RD1LF_1RE0LC_1LC1RC_0LC1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0LD1RF_1LE0RC_1RC1LC_0RC1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17564_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LG_0LE0RA_1LC1LF_1LC0LF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RG_0RE0LA_1RC1RF_1RC0RF_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17564_02 : ~halts (TM_from_str "1RB---_0LC0LB_0LD0LD_1LE1LF_0RF0RG_1LB1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0RD0RD_1RE1RF_0LF0LG_1RB1LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17564_03 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE0LB_1LC0RG_0RA1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE0RB_1RC0LG_0LA1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17564_04 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE0LB_1LC0RG_1RA1LE_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE0RB_1RC0LG_1LA1RE_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17564_05 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE1RC_1LC1RD_1RA1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE1LC_1RC1LD_1LA1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17564_06 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE1RC_1LC1RD_1RA1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE1LC_1RC1LD_1LA1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17564_07 : ~halts (TM_from_str "1RB---_0LC0LD_0LF1LA_1LE1RE_0RF1LG_1RD0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0RF1RA_1RE1LE_0LF1RG_1LD0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E F [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17564_08 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RB_1RE1LB_1LF1RC_1LA0LG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LB_1LE1RB_1RF1LC_1RA0RG_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17564_09 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0RD_1RE1LB_1LF1RG_1LD0LF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA0LD_1LE1RB_1RF1LG_1RD0RF_0LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17564_10 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_1LE1RG_0LB0RE_0RD0LG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF1RD_1RE1LG_0RB0LE_0LD0RG_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17564_11 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_1LE1RG_0LB0RE_0RD0RD_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF1RD_1RE1LG_0RB0LE_0LD0LD_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17564_12 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_1LE1RG_0LB0RE_0RD1RC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF1RD_1RE1LG_0RB0LE_0LD1LC_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17564_13 : ~halts (TM_from_str "1RB---_0LC0LF_0RE1LD_0LC1LG_1RF0LC_1LC1RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0LE1RD_0RC1RG_1LF0RC_1RC1LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17564_14 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB0RG_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB0LG_0RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
