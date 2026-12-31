(* SBC7_13353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13353_00 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0LG_0RE0RC_1LF1RB_0LA1RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13353_01 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LE_0RF0LA_1RD0RE_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13353_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LE_0RE1RG_1LA0RC_1RE1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13353_03 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD1LA_0LE1RF_1LC---_0RB0LC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RG_0LD1RA_0RE1LF_1RC---_0LB0RC_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13353_04 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD1LF_1RE0LC_1LC1RC_0LC1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RG_0LD1RF_1LE0RC_1RC1LC_0RC1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13353_05 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD1LE_0RG0LA_1RC0RF_---1RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_13353_06 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD1RE_0RE0LA_0LE1RF_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G E [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13353_07 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0LE_0LC---_0LF1LC_1RF1RA_1LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13353_08 : ~halts (TM_from_str "1RB0LB_1RC1RA_1RD0RB_1LE0RG_1LB1LF_1RD1LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13353_09 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13353_10 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RE_1LA1LC_1RF0LC_0LB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13353_11 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1LA0LE_---1LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13353_12 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1LA1LE_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13353_13 : ~halts (TM_from_str "1RB0LB_1RC1RC_1LD1RE_---0LE_0RF1LF_0LA0RG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13353_14 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LD0RE_0LA0RE_1RF---_1LG0RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
