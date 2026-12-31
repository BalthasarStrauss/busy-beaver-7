(* SBC7_13250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_0RD1LE_0LA0RB_0RE1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13250_02 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_1LE---_0LA0RA_0RC0LE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LF_1RE---_0RA0LA_0LC0RE_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_03 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD0RE_1RE1LG_0RF---_1LG1RB_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13250_04 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1LA_0LE0RB_0RG0LF_1LA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD1RA_0RE0LB_0LG0RF_1RA---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13250_05 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1LA_0LE0RB_0RG0LF_1LB---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD1RA_0RE0LB_0LG0RF_1RB---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13250_06 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1LA_0LE0RB_1RF1LF_1RG---_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD1RA_0RE0LB_1LF1RF_1LG---_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_07 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1RA_0RE1LD_1LF1RF_0LA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_08 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0LF_0RB0LE_0LA1RD_0LG1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13250_09 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0LF_0RB0LE_0LA1RD_1LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13250_10 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0LF_0RB0LE_0LA1RF_0LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_11 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RF_0RB0LE_0LA---_0RG0LA_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_12 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RF_0RB0LE_0LA---_0RG0LA_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_13 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD1RE_0LA0LE_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13250_14 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD1RE_0LA0RE_0RF0LG_1RA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
