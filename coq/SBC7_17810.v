(* SBC7_17810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17810_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_0LE1LE_0RG1LF_0LD0LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_0RE1RE_0LG1RF_0RD0RA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17810_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_1LE0LA_0RD1LF_0LE0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_1RE0RA_0LD1RF_0RE0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17810_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE0LG_0RA1LF_0LD0LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE0RG_0LA1RF_0RD0RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17810_03 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1LG_0RA1LF_1LG0LA_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE1RG_0LA1RF_1RG0RA_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17810_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_0RG1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_0LG1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17810_05 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17810_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1LB0RE_0LA0LF_0LD1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1RB0LE_0RA0RF_0RD1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17810_07 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LB_1LE1LG_0RB1LA_1RC0RE_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RB_1RE1RG_0LB1RA_1LC0LE_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17810_08 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1LE_1RE1LD_1LF0LC_0LA0RB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD1RE_1LE1RD_1RF0RC_0RA0LB_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17810_09 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_0LE0LG_0RA1LF_1LB0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RE_0RE0RG_0LA1RF_1RB0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17810_10 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17810_11 : ~halts (TM_from_str "1RB---_1LB0RC_0RE0RD_1LE1RB_1LF1LA_1LG0LE_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0LE0LD_1RE1LB_1RF1RA_1RG0RE_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17810_12 : ~halts (TM_from_str "1RB---_1LB0RC_1LG0RD_1LE1RB_1LF1LA_1LG0LE_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RG0LD_1RE1LB_1RF1RA_1RG0RE_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17810_13 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1LD_0LG0LE_0LF0RD_1LD1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA1RD_0RG0RE_0RF0LD_1RD1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17810_14 : ~halts (TM_from_str "1RB---_1LB1RC_1LE0RD_0LE1LF_1RF1LE_1LG0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1RE0LD_0RE1RF_1LF1RE_1RG0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
