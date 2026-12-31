(* SBC7_18624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18624_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LB_1LA0RB_0LD0RG_0RG---_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_18624_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LB_1LA0RB_0LD1LA_0RG---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18624_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LB_1LA0RB_0LD1RD_1RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18624_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_0LA---_1LA1RE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18624_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_1LA0RB_0LD0RG_1RC0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18624_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_1LA0RB_0LD1RD_1RC0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18624_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LG_1LA0RB_0LD1RD_1RC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18624_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RE_1RE0LE_0RF1LC_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18624_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RE_1RE0LE_0RF1LC_1LD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18624_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0LA_1RE---_1LG0RF_1LE0RB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [1] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18624_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LE_0LE---_1LA0LF_0RA1LA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18624_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LE_0LE0LC_1LA0LF_0RA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18624_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA---_0RF0RG_1LD1LE_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18624_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0LE_1RE0RF_0LC0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18624_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0LF_1RC0LB_1RA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
