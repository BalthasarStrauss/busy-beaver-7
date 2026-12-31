(* SBC7_14987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14987_00 : ~halts (TM_from_str "1RB0RF_0RC0LC_0LC1LD_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14987_01 : ~halts (TM_from_str "1RB0RF_0RC0LC_0RD1LC_1LE1RF_1LA1RG_1RE0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14987_02 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LA1RD_0RE0LB_1LC0LF_0RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RC_1RA1LD_0LE0RB_1RC0RF_0LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14987_03 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LA1RD_0RE0LB_1LC0LG_1LE0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RC_1RA1LD_0LE0RB_1RC0RG_1RE0RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14987_04 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD0LE_0LB1RF_1LC1RE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14987_05 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD0RG_0RE1LA_1LF1RC_0LC0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14987_06 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD1LC_0LB1RE_1RA1LB_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14987_07 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD1LC_0LB1RE_1RA1LB_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14987_08 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD1LE_0LE---_1RA1LF_1LG1RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14987_09 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD1LE_0LE---_1RE1LF_1LG1RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14987_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LC1LD_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14987_11 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD0RG_1RE1LD_0LB1RF_1RA1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14987_12 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD0RG_1RE1LD_1LB1RF_1RA1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14987_13 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD0RG_1RE1LD_1LE1RF_1RA1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14987_14 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1RG_1LE0RB_1RC1LF_0RB1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
