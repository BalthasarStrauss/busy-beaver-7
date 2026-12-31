(* SBC7_16910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_1RF0RA_0LG---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_1RF0RA_1LF0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_1RF0RA_1LG---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RF_0RG0RA_0LD1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RF_0RG0RA_0RE1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RF_0RG0RA_1LA1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RF_0RG0RA_1LB1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0LF0RA_0RG1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_0RG---_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16910_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16910_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16910_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16910_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_0RF0RA_1LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
