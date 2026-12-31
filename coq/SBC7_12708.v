(* SBC7_12708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_00 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_1LE0RB_0RB1RF_0RC0LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_01 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_0LE1RB_0RG1RF_1LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12708_02 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE1RB_0RG0LF_1RE1RC_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12708_03 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE1RF_1RA1RF_1LG0RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12708_04 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0RG_1RC0LF_1RG0LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12708_05 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LF_1LE0RE_1RB0LF_0LG0RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD1RF_1RE0LE_1LB0RF_0RG0LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0] [1] [1;0;1;0] [0;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_06 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE0LG_1RF0RA_1LB0LE_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12708_07 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LA_1LE1LG_1LF0LF_1LB1LC_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RA_1RE1RG_1RF0RF_1RB1RC_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12708_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12708_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE1RC_1RB1LF_0LB1LA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE1LC_1LB1RF_0RB1RA_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_0LE0RA_1LA1LF_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_0RE0LA_1RA1RF_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LC_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12708_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RE_1RB1LF_0LB1LA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LE_1LB1RF_0RB1RA_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
