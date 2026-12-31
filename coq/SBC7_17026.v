(* SBC7_17026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17026_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE1LF_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17026_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_0LE0RC_0LF0LD_1RF0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17026_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_17026_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_1RA0LF_1RC0LF_1LE0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [0] [0] [1;0;0] [1;0;1] [1;0;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17026_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_1RA0LF_1RC0LF_1LE0LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17026_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_1RA1LA_1RC0LF_1LE0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17026_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RD_0LA1LE_1LF---_1LB0LC_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0LD_0RA1RE_1RF---_1RB0RC_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17026_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RD_0RA1LB_0LF---_1LG1RF_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_17026_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RF_0LA1LD_0LD1RA_0RE0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17026_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_0LA1LE_0RF0RF_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17026_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_0LC0LC_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_0RC0RC_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17026_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LG_0LA0LF_0LD1RA_0RC0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17026_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA---_0LE0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17026_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0LF_0LD1RA_0RC0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17026_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RB_0LF---_0RC0LF_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
