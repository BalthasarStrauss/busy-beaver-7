(* SBC7_20193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20193_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_---0RF_1RD1RG_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20193_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_---1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_1RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_1RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF1LF_0RD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RG0LF_0RA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RG0RF_1LC1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RG0RF_1RB1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RG0RF_1RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RG0RF_1RG1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RF_0RG0RA_0RB1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20193_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RF_0RG0RA_0RB1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20193_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LG---_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20193_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LG---_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
