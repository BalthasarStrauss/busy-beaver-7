(* SBC7_18981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18981_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LD_0RE1RG_1LF1RC_0LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18981_01 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LB0RE_1LC0LD_0RF1LF_0LG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18981_02 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LB0RE_1LC0LD_1RG1LF_0LF1LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18981_03 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LB0RG_0RE0LD_0LF---_1LC1LA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18981_04 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1LA0LE_1LG1LD_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18981_05 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RE0LE_1LF1RG_---0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18981_06 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18981_07 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LF1RE_0RF0RA_0LG0LE_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18981_08 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LF1RE_0RF0RA_0LG0LF_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18981_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LF1RE_0RF0RA_0LG0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18981_10 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB0LF_---1RE_0RC0RA_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18981_11 : ~halts (TM_from_str "1RB0RD_1RC1RE_0RD1RC_1LE1RB_0LF---_0RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18981_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18981_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18981_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0LB1LE_1LA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
