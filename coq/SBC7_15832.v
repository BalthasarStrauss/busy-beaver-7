(* SBC7_15832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15832_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RG_0RD0LE_0LC---_0RB0LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15832_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RA_1LF1LE_---1RB_1RE0RG_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15832_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RF_1RE0LD_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15832_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15832_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1LF_0RF0LE_1LC0RB_---1RB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15832_05 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15832_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LE_0LF0LA_0RE1RB_0LC---_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RE_0RF0RA_0LE1LB_0RC---_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15832_07 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LE_0LF0LA_0RE1RB_0LC---_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RE_0RF0RA_0LE1LB_0RC---_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15832_08 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LE_0LF0LA_0RE1RB_0LC0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RE_0RF0RA_0LE1LB_0RC0LC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15832_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RE_1LE0RC_0LC1RF_0LC0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LE_1RE0LC_0RC1LF_0RC0RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15832_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15832_11 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15832_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15832_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_0LE1LD_1RF---_1LC0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15832_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_1LE1LD_0RF---_1LC0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
