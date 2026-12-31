(* SBC7_18468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18468_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC1LC_0RA0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18468_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC1LC_1RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18468_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC1LC_1RA0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18468_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC1LD_0RA0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18468_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RB1LD_0RE1RF_1RA0LB_0RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18468_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_---0RA_0RE1LB_1LF1RG_0LG0RD_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18468_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0RD_1LA1LE_0RF---_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18468_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD1RA_1LA1LE_0RF---_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18468_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE0RA_0RE---_0RF1LE_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18468_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE0RA_1LC1RE_1RF1LC_0RD1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18468_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RB0LD_1LE---_1LA0LD_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18468_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RA---_1LG0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18468_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RC---_0RG0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18468_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RC---_1LG0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18468_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_1RF1LE_0RE0LC_1RC0LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
