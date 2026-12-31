(* SBC7_12762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12762_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RA_1RE0LE_0RF1RG_1RG0RF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1RA_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_02 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RE_0LE0RB_0RF0LG_1LA1RC_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_03 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RF_1LE0RG_1RB1RG_0RD1RA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_04 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RC_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LC_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12762_05 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LG_1LF0RE_1RD1LA_0RC0LA_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RG_1RF0LE_1LD1RA_0LC0RA_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_06 : ~halts (TM_from_str "1RB---_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_07 : ~halts (TM_from_str "1RB---_0LC---_1LE1RD_0RC0LE_0LF0RA_1RD1LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12762_08 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RE_1RC1LG_1LD1RC_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LE_1LC1RG_1RD1LC_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12762_09 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE1LC_1RC1LG_1LD0RD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE1RC_1LC1RG_1RD0LD_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12762_10 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE1LC_1RC1LG_1LD0RD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE1RC_1LC1RG_1RD0LD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_11 : ~halts (TM_from_str "1RB---_0LC0LA_1RF0LD_0LE0RD_0RC1LB_0RG1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF0RD_0RE0LD_0LC1RB_0LG1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12762_12 : ~halts (TM_from_str "1RB---_0LC0LD_0RE1LA_0LG1LE_1RF0LG_1LC1RD_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LE1RA_0RG1RE_1LF0RG_1RC1LD_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_13 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RC0LE_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LC0RE_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12762_14 : ~halts (TM_from_str "1RB---_0LC0LD_0RG1RD_1LE1RC_1RF0LD_1LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
