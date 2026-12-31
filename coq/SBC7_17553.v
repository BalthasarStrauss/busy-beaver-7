(* SBC7_17553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17553_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0LB_1LE1RB_1LF0RC_0LB1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0RB_1RE1LB_1RF0LC_0RB1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17553_01 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RG_0RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LG_0LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17553_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LD_1LB1LC_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RD_1RB1RC_0RA1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17553_03 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LD_1LB1LC_0LG1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RD_1RB1RC_0RG1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17553_04 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17553_05 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD1RF_1LB1LA_0LF1RD_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0RD1LF_1RB1RA_0RF1LD_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17553_06 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD1LC_1LA0LA_0RA0LF_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD1RC_1RA0RA_0LA0RF_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_17553_07 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LC1RD_0RA0LE_1LB1LF_0LD0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RC1LD_0LA0RE_1RB1RF_0RD0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17553_08 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE0RA_1LB1LC_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE0LA_1RB1RC_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17553_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LA_1LE0LE_1LF1LC_0RB1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RA_1RE0RE_1RF1RC_0LB1LD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17553_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_1LD1LE_1LF0LA_0RE1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LB_1RD1RE_1RF0RA_0LE1LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17553_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE---_1LA1LF_0LA1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LB_0RE---_1RA1RF_0RA1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17553_12 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD---_1LE1RB_0LF0LE_1RB1LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD---_1RE1LB_0RF0RE_1LB1RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17553_13 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_0LE---_1RA1LF_0LA1LE_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_0RE---_1LA1RF_0RA1RE_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17553_14 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_0LE---_1RA1LF_0LA1LE_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_0RE---_1LA1RF_0RA1RE_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
