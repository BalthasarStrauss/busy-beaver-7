(* SBC7_13238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13238_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LF---_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LE---_0LA0LF_0RG0RB_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13238_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LD0LB_0LA---_0RG1RE_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LD1RA_0LA0LG_1LC0RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LE1RA_0LA1LF_0RD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13238_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD0RG_1LE0RB_1RC1LF_0RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13238_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE---_1LF0RG_0LA0LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE---_1LF1LB_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE---_1LF1RG_0LA0RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE---_1LF1RG_0LA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13238_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE0RB_1LF1RC_0LA0LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13238_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE0RB_1LF1RG_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE0RD_1LF1RG_0LA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13238_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE0RD_1LF1RG_0LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13238_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1RA_0RE0RD_1LF1RG_0LA0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
