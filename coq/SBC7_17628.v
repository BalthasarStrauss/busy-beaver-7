(* SBC7_17628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17628_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LC_1LE1LD_1RG1LF_0LD1LA_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RC_1RE1RD_1LG1RF_0RD1RA_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17628_01 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RB_0LE0LG_0LF0LD_0RG1LA_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LB_0RE0RG_0RF0RD_0LG1RA_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17628_02 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG1LA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG1RA_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17628_03 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG1LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG1RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17628_04 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RD0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LD0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17628_05 : ~halts (TM_from_str "1RB---_0RC1LD_0LD1RG_1LE0LA_0RC1LF_0LG1RB_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD1LG_1RE0RA_0LC1RF_0RG1LB_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17628_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0RG_1LE0RG_1LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RD0LG_1RE0LG_1RA1RF_0RG0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17628_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_0LB1LF_0LB0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_0RB1RF_0RB0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17628_08 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LB_1LD0LA_0RE0RG_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RB_1RD0RA_0LE0LG_0RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17628_09 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LB_1LD0LA_0RE0RG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RB_1RD0RA_0LE0LG_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17628_10 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LG_1LF0LA_0RG0LB_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RG_1RF0RA_0LG0RB_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17628_11 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LG_0LF1RD_0RA0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RG_0RF1LD_0LA0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17628_12 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1RC1LB_1LF0LG_0RG0LB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1LC1RB_1RF0RG_0LG0RB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17628_13 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LF_0RD0LA_0LG1RB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RF_0LD0RA_0RG1LB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17628_14 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LF_0RD0LA_1RD0LG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RF_0LD0RA_1LD0RG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
