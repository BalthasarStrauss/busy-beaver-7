(* SBC7_14705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14705_00 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD1RA_0LE---_1LF0LG_1LB0LE_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14705_01 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD1LF_1LE0LF_0LC0RC_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14705_02 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RE_1RA0LE_1RF1LD_0RG---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14705_03 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RE_1RA0LE_1RF1LD_1RG---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14705_04 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RE_1RA0LE_1RF1LD_1RG---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_14705_05 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LF_1LE0RG_0LB---_0LC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14705_06 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RD_1RE0RA_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14705_07 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RF_0LE0RA_0LA1LE_1RG0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14705_08 : ~halts (TM_from_str "1RB0RC_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14705_09 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RF_1LA1RE_0LC0LE_0RG0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14705_10 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RG_1LA1RE_0LF0LE_1LB---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_14705_11 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD1RE_---0LE_0RF1LF_0LA0LG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14705_12 : ~halts (TM_from_str "1RB0RC_1RC1LD_1RD1RG_0RE0LF_1LA---_1RB1LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14705_13 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD---_1LE1RG_0LB1RF_0LB0LF_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_14705_14 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0LC_1RE0RG_0LB0LF_1LE0LG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.
