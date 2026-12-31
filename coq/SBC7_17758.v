(* SBC7_17758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17758_00 : ~halts (TM_from_str "1RB---_1LC1LF_0RA0LD_1LE0RG_1LF0LG_1LA1RD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LA0RD_1RE0LG_1RF0RG_1RA1LD_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17758_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RE1LD_0LE1LG_1LF0RF_1RE1LA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LE1RD_0RE1RG_1RF0LF_1LE1RA_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17758_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0RD_1LG1RC_1LE1LF_1RD0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LE0LD_1RG1LC_1RE1RF_1LD0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17758_03 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1LD_0LE1LG_1LF0RF_1RE1LA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LF1RD_0RE1RG_1RF0LF_1LE1RA_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17758_04 : ~halts (TM_from_str "1RB---_1LC1RC_0LE0RD_1RG1RC_1RA1LF_0LC0LA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RE0LD_1LG1LC_1LA1RF_0RC0RA_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17758_05 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LD_0RE0LG_1RG1LC_1RA0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RD_0LE0RG_1LG1RC_1LA0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17758_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA1LG_0RF0RA_1RB1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RA1RG_0LF0LA_1LB1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17758_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA1LG_0RF0RF_1RB1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RA1RG_0LF0LF_1LB1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17758_08 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE0LC_1LF1LG_1LA0RD_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE0RC_1RF1RG_1RA0LD_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17758_09 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE0RA_1LF0LG_1LA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE0LA_1RF0RG_1RA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17758_10 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE0RG_1LF0LG_1LA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE0LG_1RF0RG_1RA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17758_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LF_1RD0RA_0LG0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RF_1LD0LA_0RG0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17758_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LF_1RD0RA_0LG0RD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RF_1LD0LA_0RG0LD_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17758_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LG_0RF0RA_1RB1LD_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RG_0LF0LA_1LB1RD_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17758_14 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LG0LB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RG0RB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
