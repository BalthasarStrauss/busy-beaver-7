(* SBC7_16792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16792_00 : ~halts (TM_from_str "1RB1RC_1RC0LA_0RD0LC_1LE1RF_1LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16792_01 : ~halts (TM_from_str "1RB1RC_1RC0LA_0RD1RE_1LE1RF_0LF---_0RG0LC_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16792_02 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16792_03 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16792_04 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD0LG_0RE1RE_1LF0RA_1LG---_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16792_05 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD1LC_1LE1RF_0LB---_1RA0RG_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16792_06 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16792_07 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD0RE_0LB0LA_1RF1RC_0RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16792_08 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD1RE_---0LE_0RF1LF_0LG0RB_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16792_09 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD1RE_---0LE_0RF1LF_1LG0RB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16792_10 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD1RE_---0LE_0RF1LF_1LG0RB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16792_11 : ~halts (TM_from_str "1RB1RC_1RC0LD_0LD0RE_---0LE_0RA1RF_1LG0RB_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_16792_12 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RF_1LC0RE_0RB---_1RG1LA_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B G C [1] [1] [1;0] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16792_13 : ~halts (TM_from_str "1RB1RC_1RC0LE_1LD0RD_0RG1LA_---1LF_1RG1LA_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16792_14 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RG_1LB1RF_0LA1LB_0RA0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
