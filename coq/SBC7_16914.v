(* SBC7_16914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1LC1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1LF1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1RB1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1RE1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1RG1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16914_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16914_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16914_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
