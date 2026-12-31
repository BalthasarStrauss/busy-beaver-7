(* SBC7_16470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_16470_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RB_0LE0LA_0LA---_1RB1LD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16470_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LE_1RF0LC_1LD0RC_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16470_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_---0LC_1RF0RC_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16470_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_0LD0LC_1RF0RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16470_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_0LE0LC_1RF0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16470_05 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_0LE0LC_1RF0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16470_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0RF0LE_1LD0LC_0RE1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16470_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0RF0LE_1LD0LE_0RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16470_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RC1RE_1LD1LF_0RF0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16470_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LC_0RE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16470_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RE_0LF0LE_0RA0LC_1RE1LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16470_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1LE_0LE0RC_0LA0RE_0LB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1RE_0RE0LC_0RA0LE_0RB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16470_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RD_0RB0LE_1LA0LF_0RE1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16470_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RD_0RB0LE_1LA0LF_1RA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16470_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
