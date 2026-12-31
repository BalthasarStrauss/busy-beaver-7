(* SBC7_13954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_01 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0LE0RG_1RB0LB_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_02 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0LE0RG_1RB0LB_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0LE0RG_1RB0LB_0RD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_04 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_05 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13954_06 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RB_1RE1RF_0LF0LB_1RG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_13954_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RF_1LB---_1LG1LF_0RG0LF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LF_1RB---_1RG1RF_0LG0RF_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13954_08 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_1LA0RB_0LF0LG_1LB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1RC_1RA0LB_0RF0RG_1RB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13954_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_1LD0RB_0LF0RC_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1RC_1RD0LB_0RF0LC_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13954_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_1LD0RB_0LF0RC_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1RC_1RD0LB_0RF0LC_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RE_0LB1LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13954_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RE_0LB1LB_0RF0LB_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_13 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RE_0LB1LB_0RG0RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13954_14 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RE_1LC1LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
