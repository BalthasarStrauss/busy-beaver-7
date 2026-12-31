(* SBC7_16182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16182_00 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1LF0LG_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1RF0RG_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16182_01 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1LF1LG_0LA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1RF1RG_0RA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16182_02 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1LF1LG_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1RF1RG_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16182_03 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1LF1LG_0LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1RF1RG_0RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16182_04 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1RF0LG_0LA1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1LF0RG_0RA1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16182_05 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1RF0LG_0LA1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1LF0RG_0RA1RF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16182_06 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1RF1LG_0LA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1LF1RG_0RA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16182_07 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1RF1LG_0LA1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1LF1RG_0RA1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16182_08 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_1LA0RF_1RF1LG_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LD_1RA0LF_1LF1RG_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16182_09 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RF_1LB1LE_0LD0LG_1RD0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LF_1RB1RE_0RD0RG_1LD0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16182_10 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RG_0LA---_0LF1LC_1RA0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LG_0RA---_0RF1RC_1LA0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16182_11 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD1LG_1LA0RF_1LF0RD_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD1RG_1RA0LF_1RF0LD_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16182_12 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD1RA_0LA0RF_0LA1RD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16182_13 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0LA_1LB0RC_0LD0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD0RA_1RB0LC_0RD0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16182_14 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0LA_1LB0RC_0LD0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD0RA_1RB0LC_0RD0RF_1RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
