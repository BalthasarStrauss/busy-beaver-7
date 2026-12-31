(* SBC7_17484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17484_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LF_1LA1RB_1LC1RB_0LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RF_1RA1LB_1RC1LB_0RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_01 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1LG_1LF---_0RG0LC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1RG_1RF---_0LG0RC_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1LG_1LF---_1RD0LC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1RG_1RF---_1LD0RC_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_03 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD0RC_1LA0LF_1LD0LG_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD0LC_1RA0RF_1RD0RG_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_04 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD0RC_1LA0LF_1LD1LF_0LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD0LC_1RA0RF_1RD1RF_0RA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17484_05 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD0RC_1LA0LF_1LD1LG_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD0LC_1RA0RF_1RD1RG_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17484_06 : ~halts (TM_from_str "1RB0LE_1LC---_0LA0LD_1LE0LC_1LF0RF_0RG0RD_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RA0RD_1RE0RC_1RF0LF_0LG0LD_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F A [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17484_07 : ~halts (TM_from_str "1RB0LE_1LC---_0RF0LD_1LE0LA_1LC0RG_1RE0LC_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0LF0RD_1RE0RA_1RC0LG_1LE0RC_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_08 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RF0RD_0LA1LE_0LF0RG_1RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LF0LD_0RA1RE_0RF0LG_1LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_17484_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LF1LD_0LE---_0LB0RF_1RC0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0RF1RD_0RE---_0RB0LF_1LC0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [0] [0;1;0] [0] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE0RF_1RB0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE0LF_1LB0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0LG_1RB0LF_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0RG_1LB0RF_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17484_13 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LC_1LA1LG_0LF---_0RD1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RC_1RA1RG_0RF---_0LD1LG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17484_14 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LA_1LD1LA_1LC1LF_0LG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LD1RA_1RD1RA_1RC1RF_0RG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
