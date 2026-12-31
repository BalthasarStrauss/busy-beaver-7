(* SBC7_17357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17357_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RA_1LE0LF_0RB1LD_1LG0LE_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LA_1RE0RF_0LB1RD_1RG0RE_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17357_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LG0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RG0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17357_02 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RB_1LE0LB_1LG1LF_1LE0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LB_1RE0RB_1RG1RF_1RE0RE_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17357_03 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RB_1LE1RD_1LG1LF_1LE0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LB_1RE1LD_1RG1RF_1RE0RE_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17357_04 : ~halts (TM_from_str "1RB---_1LC0LC_0RG1LD_0LE0LB_1LF0RG_0RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LG1RD_0RE0RB_1RF0LG_0LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17357_05 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LB_1LE0RG_1LF1RE_0RG1LB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RB_1RE0LG_1RF1LE_0LG1RB_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17357_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LE0LB_1LF0RG_0RE0LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RE0RB_1RF0LG_0LE0RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17357_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1RD_1RB1LE_0LB0LF_1LD0RC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LG1LD_1LB1RE_0RB0RF_1RD0LC_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17357_08 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF0LE_1LF0RC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF0RE_1RF0LC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17357_09 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LD_1LE1LA_1LC0LG_1RB1RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RD_1RE1RA_1RC0RG_1LB1LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17357_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1LE0LC_0LF1LA_0RG0LE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB1RD_1RE0RC_0RF1RA_0LG0RE_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17357_11 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RC_1LA1RE_1LF0LF_1LB1LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD1LC_1RA1LE_1RF0RF_1RB1RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17357_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LE0RF_1LF1LF_0LG0LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RE0LF_1RF1RF_0RG0RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17357_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RG0LD_1LE1LG_1RF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG0RD_1RE1RG_1LF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17357_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RF0LB_1RA1LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RF_0LF0RB_1LA1RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
