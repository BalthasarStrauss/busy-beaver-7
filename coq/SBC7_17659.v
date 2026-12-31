(* SBC7_17659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17659_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA0LD_1RC---_1LF1RG_1LA0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RA0RD_1LC---_1RF1LG_1RA0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_01 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LE1RD_1RC---_1RG0LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RE1LD_1LC---_1LG0RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RD1RD_1LA0LG_1LD1LB_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LD1LD_1RA0RG_1RD1RB_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1LD_0RA1RB_1LF---_0RB0LB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA1RD_0LA1LB_1RF---_0LB0RB_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1LD_0RA1RB_1LF---_1RG0LB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA1RD_0LA1LB_1RF---_1LG0RB_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17659_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RA0LD_1LC0RE_0RG1LF_0LB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LA0RD_1RC0LE_0LG1RF_0RB0RF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_06 : ~halts (TM_from_str "1RB0LE_0LC1LF_1LA0RD_1RC0RB_1LD---_0LG0LC_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1RA0LD_1LC0LB_1RD---_0RG0RC_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17659_07 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE0RD_1RE1LG_0RB1LF_0RD0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE0LD_1LE1RG_0LB1RF_0LD0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17659_08 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RE1LD_1LA0LG_1LF0RC_1RB0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LE_0LE1RD_1RA0RG_1RF0LC_1LB0RF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_09 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RC_1RE1RF_1RC0LG_1LE0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LC_1LE1LF_1LC0RG_1RE0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17659_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE1RG_1LG1LF_0LE0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE1LG_1RG1RF_0RE0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17659_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0LD_1LB0LG_0LF1RA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0RD_1RB0RG_0RF1LA_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17659_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0LD_1RA1LG_0LF1RA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0RD_1LA1RG_0RF1LA_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17659_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_0LA1RG_1LF1LD_0LA0LD_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_0RA1LG_1RF1RD_0RA0RD_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17659_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF0LG_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF0RG_0RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
