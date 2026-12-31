(* SBC7_16912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_1RF0RA_1LF0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_1RF0RA_1LG---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_1RF0RA_1RA0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RB_1RF0RA_1RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RA0RF_0RG0RA_0LB1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LE_1RA0RB_0RF0RA_0RG---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LE_1RA0RB_1LF0RA_0RD1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LG0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16912_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LG1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0RG---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0RG---_0RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0RG---_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_1LF0RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16912_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_1LG---_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
