(* SBC7_18071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RF_0LA0RF_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RG_0LA0RF_1LF0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC0RF_0LA1LA_1RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0LD_0RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0RF_0RG0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0RF_1RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RG_0LA0RF_1LE0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB---_0LA0LF_0RG0RB_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18071_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LD0LB_0LA---_0RG1RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LE---_0LA0LF_0RG0RB_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1RE_1LE1RA_1LC0RD_0LA0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1RG_1LE---_1RA0LG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RE_1LE1RA_0RD0LE_0LA0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RE_1LE1RA_0RD1LE_0LA0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18071_14 : ~halts (TM_from_str "1RB0LB_0RC1LG_0RD1RF_1LE---_1LF1RA_0RE0RB_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
