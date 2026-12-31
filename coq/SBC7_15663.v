(* SBC7_15663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15663_00 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RC_1LE1RG_0LB0RF_1LE0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15663_01 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RC_1LE1RG_0LB1RF_0RD0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15663_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RE_1LE1RG_0LB0RF_0RA0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15663_03 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RE_1LE1RG_0LB0RF_0RD0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15663_04 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RG_1LE1RF_0LB0RF_1RA0LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15663_05 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0RD_0RG0LE_0LF---_1LA1RC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15663_06 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0RD_0RG0LE_0LF---_1LA1RF_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15663_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15663_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RE_1LA1RD_0RF0LC_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15663_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RE_1LA1RD_0RF0LC_0LA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15663_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RE_1LA1RD_0RF0LC_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15663_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RE_1LA1RD_0RG0LF_0LD---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15663_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0RD_0RF0LC_0RE1LF_0LA0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15663_13 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0RD_0RF0LC_0RE1LF_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15663_14 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0RD_0RF0LC_0RE1LF_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.
