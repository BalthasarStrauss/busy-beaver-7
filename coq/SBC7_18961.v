(* SBC7_18961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18961_00 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RG_1RC0RB_0RD1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18961_01 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RG_1RC0RB_0RG1RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18961_02 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC0RB_0RD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18961_03 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC0RB_0RD1RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18961_04 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC1RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_05 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RD0LB_---0RE_1RF1LA_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_06 : ~halts (TM_from_str "1RB0RD_1LC0LG_---0RA_0RE1LC_1LF1RG_0LG1RB_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_07 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1RE0LF_0RF0RE_0LA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_08 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1RE0LG_0RG0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18961_09 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1RE0RD_1RC0RF_1LC---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18961_10 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1RE0RD_1RC0RF_1LC---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_11 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_0LB0RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18961_12 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_0LB1RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_13 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB0RA_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18961_14 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB0RA_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
