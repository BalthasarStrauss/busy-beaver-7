(* SBC7_17725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17725_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17725_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RD1RD_1LA0LG_1LD1LB_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LD1LD_1RA0RG_1RD1RB_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17725_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LA1RD_1LA---_1LF1LD_1LA0LC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_0RA1LD_1RA---_1RF1RD_1RA0RC_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17725_03 : ~halts (TM_from_str "1RB0LE_0LC1LF_0RD1LB_1RE0LC_1LC1RC_0LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_0LD1RB_1LE0RC_1RC1LC_0RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17725_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1RG_1RA1LC_0LE1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA1LG_1LA1RC_0RE1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17725_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_1LD1LE_1LF1RE_0LA1LF_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_1RD1RE_1RF1LE_0RA1RF_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17725_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0LD_1LB0LG_1RB1RF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0RD_1RB0RG_1LB1LF_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17725_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0LG_1LF1LG_0LA0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0RG_1RF1RG_0RA0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17725_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LG_0LA1RE_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RG_0RA1LE_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17725_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RG_1LF1LF_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LG_1RF1RF_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17725_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LG_1LF1LF_0LA0RD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RG_1RF1RF_0RA0LD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17725_11 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RA_1LA1LG_1LF1LB_1RE0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LA_1RA1RG_1RF1RB_1LE0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17725_12 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA1RG_1LF0RA_0LA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA1LG_1RF0LA_0RA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17725_13 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RD_0RA0RF_0LF---_0LA1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LD_0LA0LF_0RF---_0RA1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17725_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
