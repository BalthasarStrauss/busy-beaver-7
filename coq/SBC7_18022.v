(* SBC7_18022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_0LB1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_0RD1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RA1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RF_0RE1LA_1RA1RG_---0RE_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RF_1LE1LA_1RA1RG_---0RE_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RF_1LE1LA_1RA1RG_---0RE_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_0LE1LA_1RF0RF_1RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_0LE1LA_1RF1LC_1RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_1RE1LA_1RF0RF_1RA1RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_1RE1LA_1RF1LC_1RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18022_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RE_1LA1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18022_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RC_1LB1RF_1RG0LD_0RA0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18022_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1RG0LE_1LF1LA_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18022_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RE_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_18022_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LE_0LC1LA_0RB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
