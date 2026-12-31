(* SBC7_19056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19056_00 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LE_1RF0LC_0RF1RD_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19056_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RA_0RA0LE_0LG1LF_1LE0RD_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LA_0LA0RE_0RG1RF_1RE0LD_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19056_02 : ~halts (TM_from_str "1RB0RE_1RC0LA_0RD1RC_1LE0RB_0LF---_1RA0LG_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19056_03 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LC0LD_1RE0LB_0RF1LG_0LB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19056_04 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0LA_0LE1LB_0RF---_1LG0RB_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19056_05 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0LA_0LE1LB_1RF---_0RA0LG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19056_06 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0LA_0LE1LB_1RF---_0RA1LG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C C F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19056_07 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0LA_0LE1LB_1RF0RG_0RA1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C C F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19056_08 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_1LE0LA_1RF0LG_1LB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19056_09 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19056_10 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD1LG_0RE1RE_0RF---_1LG1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19056_11 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD0LF_1LE1RB_0LB0RF_0RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19056_12 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1LG_0LE1LE_0RF---_1LG1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19056_13 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1RF0LA_0LF---_0LG1RA_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19056_14 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1RF0LA_0LF---_0LG1RA_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
