(* SBC7_15185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15185_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1LC0LB_0RB1LA_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15185_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1LC0LD_0LD1LA_1RA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15185_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1LC0LE_1LC1LA_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15185_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1LC1RF_1RA1LA_0LC1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15185_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1RE0LD_1LB1LA_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15185_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE1LD_1RE1RB_0RG0LF_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15185_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1LG---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15185_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15185_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_1LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15185_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RF0LD_0RE0RG_1LA0RC_0LA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15185_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LB0LD_1LE1LA_0RD0LA_0RB0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RB0RD_1RE1RA_0LD0RA_0LB0RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15185_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LB0LD_1LE1LA_0RD0LA_0RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RB0RD_1RE1RA_0LD0RA_0LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15185_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LB0LD_1LE1LA_0RD0LA_0RB1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RB0RD_1RE1RA_0LD0RA_0LB1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15185_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LB0LD_1LE1LA_0RF0LA_0RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RB0RD_1RE1RA_0LF0RA_0LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15185_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LB0LD_1LE1LA_1RB0LA_0RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RB0RD_1RE1RA_1LB0RA_0LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
