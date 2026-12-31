(* SBC7_13941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13941_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RB_1RE0LA_0RF1LF_1LC1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13941_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RD_1RE0LA_0RF0LG_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13941_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13941_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13941_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13941_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13941_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_0LE1RE_1LF0RA_1RD0LG_0LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13941_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_0LE1RE_1LF0RA_1RD0LG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13941_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_0LF1LC_1RE1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RA_1RD1LE_0RF1RC_1LE1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13941_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_1LA1LF_0RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RA_1RD1LE_1RA1RF_0LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13941_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_1LA1LF_1RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RA_1RD1LE_1RA1RF_1LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13941_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LF_1LD1RE_1LA1LF_1RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RF_1RD1LE_1RA1RF_1LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13941_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LF_1RE0RC_0LF1RB_1LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13941_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LF_1RE0RG_0LF1RB_1LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13941_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LG_1LD1RE_1LA1LF_0RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RG_1RD1LE_1RA1RF_0LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
