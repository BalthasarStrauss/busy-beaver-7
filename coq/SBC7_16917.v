(* SBC7_16917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_1RD0RA_0LD1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_1RD0RA_1LA1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1RF_1RD0RA_1LC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1RF_1RD0RA_1RB1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0RB_0RD0RA_0LG1LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0RB_0RD0RA_0RB1LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16917_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0RB_0RF0RA_0RG1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RG_1RA0RB_0RF0RA_0RD---_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RG_1RA0RB_0RF0RA_0RD---_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RG_1RA0RB_0RF0RA_0RD---_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RG_1RA0RB_0RF0RA_0RG---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RG_1RA0RB_1RF0RA_0LC---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_0RF0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_0RG---_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16917_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_1RF0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
