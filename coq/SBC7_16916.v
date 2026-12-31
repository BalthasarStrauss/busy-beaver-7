(* SBC7_16916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LB1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LD1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LD1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LF1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LF1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LG1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RB1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RB1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RB1LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RE1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RE1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RG1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LA1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LB1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16916_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LB1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
