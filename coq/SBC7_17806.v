(* SBC7_17806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17806_00 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE---_0LA1LF_1LB0LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE---_0RA1RF_1RB0RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17806_01 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_1RC0LE_0LA1LF_1LB0LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_1LC0RE_0RA1RF_1RB0RA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_17806_02 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0RE_1LE0LA_1LF0RF_1LG0LA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0LD0LE_1RE0RA_1RF0LF_1RG0RA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17806_03 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D E [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RG_0RA1LF_0LB0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LG_0LA1RF_0RB0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RG_1RA1LF_0LB0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LG_1LA1RF_0RB0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB1LC_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB1RC_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_1RA1LF_0LB0RG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_1LA1RF_0RB0LG_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RF_1RA1LC_0RC0LB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LF_1LA1RC_0LC0RB_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RE_0RG1LF_0LB1LG_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LE_0LG1RF_0RB1RG_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE1RE_0LG1LF_0LB1LA_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE1LE_0RG1RF_0RB1RA_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE1RG_1RB1LF_0LB1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE1LG_1LB1RF_0RB1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17806_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_1LB1LF_0RF1LF_1LG0LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LE_1RB1RF_0LF1RF_1RG0RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17806_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB1LA_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB1RA_1RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17806_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LE_1LE1RE_0RC1LF_0LE1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RE_1RE1LE_0LC1RF_0RE1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
