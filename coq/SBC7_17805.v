(* SBC7_17805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17805_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LB0RD_1LE1LA_0RF0LD_0RG1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB0LD_1RE1RA_0LF0RD_0LG1RA_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17805_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RG0LD_0LE1RC_1LA1LB_1LF0RD_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LG0RD_0RE1LC_1RA1RB_1RF0LD_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17805_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_1RE0LG_1LC0RF_1RD0RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_1LE0RG_1RC0LF_1LD0LG_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_17805_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RD0LD_0RE1LF_1RF1RG_1LD1LB_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LD0RD_0LE1RF_1LF1LG_1RD1RB_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F B [1] [1] [0;1;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17805_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1RB1LE_1LF0LD_0LG1LA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1LB1RE_1RF0RD_0RG1RA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17805_05 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1RA1LF_0RF0RG_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1LA1RF_0LF0LG_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17805_06 : ~halts (TM_from_str "1RB---_0LC1LE_1LF0RD_0LE0LA_0RF0LC_1RG0LD_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RF0LD_0RE0RA_0LF0RC_1LG0RD_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17805_07 : ~halts (TM_from_str "1RB---_0LC1LE_1LF0RD_0LE0LA_0RF0LC_1RG0LD_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RF0LD_0RE0RA_0LF0RC_1LG0RD_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17805_08 : ~halts (TM_from_str "1RB---_0LC1LF_0LA1RD_1RE0RG_1LB0RD_0LG0RG_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0RA1LD_1LE0LG_1RB0LD_0RG0LG_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17805_09 : ~halts (TM_from_str "1RB---_0LC1LG_0LF1RD_0RE0LC_1LC1RB_0RA1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0RF1LD_0LE0RC_1RC1LB_0LA1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17805_10 : ~halts (TM_from_str "1RB---_0LC1RB_0RE0RD_1RC0LF_1LF1LA_1LG0LG_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0LE0LD_1LC0RF_1RF1RA_1RG0RG_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17805_11 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_1LE0LG_1LC0LB_0RA0RG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1LF0RD_1RE0RG_1RC0RB_0LA0LG_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17805_12 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1LB0RB_1RC0LG_0RD1RD_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RE1RD_1RB0LB_1LC0RG_0LD1LD_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17805_13 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RC_1LE0RB_1RB1LF_0LE0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RD1LC_1RE0LB_1LB1RF_0RE0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17805_14 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RC_1LE0RB_1RC1LF_0LE0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RD1LC_1RE0LB_1LC1RF_0RE0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
