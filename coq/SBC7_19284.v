(* SBC7_19284.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19284) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19284_00 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LC0LD_0LE1LD_1RA1RF_1RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19284_01 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_0RE0LD_0LC1LB_1LA---_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19284_02 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_0LF0LE_1RG1LD_1RA1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D F [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19284_03 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LC1RF_0LB1LE_1RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19284_04 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1LD_0LE0RA_0LA1LB_1RD0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19284_05 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1LD_0LE0RA_1LF1LB_1RD0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19284_06 : ~halts (TM_from_str "1RB0RG_1RC1RG_0RD1LF_1LE1RB_0RC0LC_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_19284_07 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19284_08 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RA_0RF0LE_1LB0LC_---1RC_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19284_09 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LD_0LA1RF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19284_10 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LE_0LA1RF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19284_11 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LF_0LA1RF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19284_12 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LE0LD_0RE---_1RF1LG_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19284_13 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LF0RD_0RE1RG_1RC---_1LB1LF_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_0RF0LD_0LE1LG_1LC---_1RB1RF_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19284_14 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LF0RD_0RE1RG_1RC---_1LB1LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_0RF0LD_0LE1LG_1LC---_1RB1RF_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
