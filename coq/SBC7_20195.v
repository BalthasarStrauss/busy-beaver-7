(* SBC7_20195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20195_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_1RF0RA_1RA0LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_1RF0RF_1RD1RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20195_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LB1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LD1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LD1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20195_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0LF1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20195_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RB1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RB1LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20195_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_0RB1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LB1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LB1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20195_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LG1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
