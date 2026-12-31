(* SBC7_17751.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17751) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17751_00 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RE_1LE1RB_0LF1LF_0LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD0LE_1RE1LB_0RF1RF_0RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17751_01 : ~halts (TM_from_str "1RB---_0RC1LG_1LC0RD_1RB0LE_1LF1LD_0LD0LA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RC0LD_1LB0RE_1RF1RD_0RD0RA_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17751_02 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LD_1LB1LC_0LA1RB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RD_1RB1RC_0RA1LB_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17751_03 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE1LD_1LB1LC_0LA1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE1RD_1RB1RC_0RA1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17751_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RE_1LD1LE_1RB0LF_1LG0LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LE_1RD1RE_1LB0RF_1RG0RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17751_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LE0RE_1LG0LF_0LE1LC_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RE0LE_1RG0RF_0RE1RC_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17751_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LC_1RG1LF_0LG0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RC_1LG1RF_0RG0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17751_07 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_0LE1RB_1LF1LC_1RE0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_0RE1LB_1RF1RC_1LE0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17751_08 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17751_09 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1LD_1LE1RB_1LC1LF_0LG0LE_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0LD1RD_1RE1LB_1RC1RF_0RG0RE_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17751_10 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17751_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE0RF_0RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE0LF_0LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17751_12 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1RB_0RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE1LB_0LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_17751_13 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LB1LF_0LE1LD_0LB0LA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LG_1RB1RF_0RE1RD_0RB0RA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17751_14 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LB1LF_0RC1LD_0LE0LA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LG_1RB1RF_0LC1RD_0RE0RA_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
