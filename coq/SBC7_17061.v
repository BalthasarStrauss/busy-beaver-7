(* SBC7_17061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17061_00 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD0LC_0LA---_1LE1LF_0LG1LA_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17061_01 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD0LC_1LE---_1RB1LF_0LG1LA_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17061_02 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD0RE_1RE0LE_0RF1RC_1LC1RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17061_03 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD0RE_1RE1RG_0RF0LE_1LC1RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17061_04 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17061_05 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17061_06 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17061_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RD_0LA0LF_0LE1LC_0RA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0LD_0RA0RF_0RE1RC_0LA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17061_08 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17061_09 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LA_0LA1LE_0RF0RF_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17061_10 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LA_0LA1LE_1RD0RF_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17061_11 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LA_1LA1LE_---0LF_0LC0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1RA_1RA1RE_---0RF_0RC0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17061_12 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LA_1LA1LE_---0LF_1RD0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1RA_1RA1RE_---0RF_1LD0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17061_13 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RF_0LA---_0LE0LB_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17061_14 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RF_0LA0RB_0LE0LB_0RD0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
