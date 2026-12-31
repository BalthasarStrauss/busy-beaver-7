(* SBC7_18319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18319_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LA1RD_0RE---_1RF1RC_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18319_01 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0LG_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18319_02 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0LG_1RF0LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18319_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18319_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1RF0LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18319_05 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RE1RD_1LC1LD_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18319_06 : ~halts (TM_from_str "1RB0LB_1LA0RC_0RD0RG_1LF1RE_1RC0LC_0LE0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_18319_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_0LE1LF_1RE0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18319_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE0LB_0RE0RF_0RA0RG_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G E [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18319_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE0LB_0RE0RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18319_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE1LF_0RC0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18319_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE1LF_0RE0RF_0RA0RG_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18319_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE1LF_1RE0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E F [1] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18319_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LD1LC_1RD1RE_---0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18319_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LD1LC_1RE---_1RF0RG_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
