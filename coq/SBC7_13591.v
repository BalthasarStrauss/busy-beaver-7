(* SBC7_13591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13591_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1RF_1LE1RG_0LB0RC_1LD---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_13591_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA0LD_0LE0RF_1RC0RE_0RG---_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13591_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA0RD_0LE---_1RC0LG_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13591_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_1LE0RF_---0LC_1RC1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13591_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_1LE0RF_---0LC_1RC1RG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13591_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0LE0LA_1LF0RG_0RC1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13591_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0LE0LA_1RA1LA_0RG---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13591_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0LE0LA_1RA1LA_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_13591_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0LE1LC_1LA1LD_1RG1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_0RE1RC_1RA1RD_1LG1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13591_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1RB0LF_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13591_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1RB0LF_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13591_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1RB1RC_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=110 d1=100 d1a=- *)
Lemma sbc7_13591_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1RA1LE_1LC0RB_---1RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;1] [1] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0101 d1a=01 *)
Lemma sbc7_13591_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1RE0LD_1LC0RF_0RC0LG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;1] [1;0;1;0] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13591_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RE_1LB1LD_0RG1RF_0LA0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
