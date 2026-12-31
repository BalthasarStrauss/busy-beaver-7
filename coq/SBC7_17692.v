(* SBC7_17692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17692_00 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_1LB0RE_0LA0LF_0LD1LG_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LF_1RB0LE_0RA0RF_0RD1RG_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17692_01 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RE_1LD1LE_0LF0LA_1RB0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LE_1RD1RE_0RF0RA_1LB0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17692_02 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RA_1LE0RC_1RB0LF_1LG1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LA_1RE0LC_1LB0RF_1RG1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17692_03 : ~halts (TM_from_str "1RB---_1LB0RC_1RG0RD_1LE1RB_1LF1LC_1LG0LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LG0LD_1RE1LB_1RF1RC_1RG0RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17692_04 : ~halts (TM_from_str "1RB---_1LC0LA_0RE1LD_0LE0LG_1LB0RF_1RE1LF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0LE1RD_0RE0RG_1RB0LF_1LE1RF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17692_05 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0RD_0LF1RE_0RC0LD_1RC1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD0LD_0RF1LE_0LC0RD_1LC1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17692_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0LE0LF_0RC0RC_1LG1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0RE0RF_0LC0LC_1RG1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17692_07 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1LD_0LE0LB_1LF0RG_0RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE1RD_0RE0RB_1RF0LG_0LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17692_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17692_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RD_0LF1RE_1LF1RB_1RB0LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LD_0RF1LE_1RF1LB_1LB0RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17692_10 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RD_0LF1RE_1LF1RB_1RB0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LD_0RF1LE_1RF1LB_1LB0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17692_11 : ~halts (TM_from_str "1RB---_1LC0LD_0LA1LD_0RD1LE_1LF0LB_0RG0RB_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA1RD_0LD1RE_1RF0RB_0LG0LB_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17692_12 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LA_1LE1RE_0RF1LG_1RD0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RF1RA_1RE1LE_0LF1RG_1LD0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E F [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17692_13 : ~halts (TM_from_str "1RB---_1LC0LE_1LE1RD_0RC1RD_0LF0RB_0LA1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RE1LD_0LC1LD_0RF0LB_0RA1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17692_14 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_0RC1LF_1LD1RD_0LD1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_0LC1RF_1RD1LD_0RD1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
