(* SBC7_15159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15159_00 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1RE1RA_1LC1LB_0LA0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15159_01 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1RE1RA_1LC1LB_1LA0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=0101 *)
Lemma sbc7_15159_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD1RA_0LE1LB_0LA1LD_0RD0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15159_03 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD---_1LE1RE_0RA0LF_1LA1RF_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15159_04 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD---_0RE0RA_1RB0LF_1LE1RF_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15159_05 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD---_0RE0RA_1RB0LF_1LE1RF_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15159_06 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD---_1RE1RE_0RA0LF_1LA1LE_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15159_07 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15159_08 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15159_09 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15159_10 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RE_1RE0LD_0RF1RC_0LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15159_11 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RF_0LE1LA_0RF1LC_0LA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LF_0RE1RA_0LF1RC_0RA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15159_12 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RF_0LE1LA_0RF1LC_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LF_0RE1RA_0LF1RC_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15159_13 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1RA_0LE1LF_1RF1LD_0RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15159_14 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
