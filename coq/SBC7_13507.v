(* SBC7_13507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1LD0LE_0RB1RD_1RA0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1LD1LE_1RB0RA_1RA0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1LE1LD_1RB0RD_1RA0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1RE1LA_0RD1LE_1RA0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13507_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LA_1RE0LF_0RB1LD_0RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13507_05 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LD_0RE0LG_1LE1RF_0RD1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13507_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LE_1LC---_0RB1LA_1RA0RG_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LD0LE_0RB1RD_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LD1LE_1RB0RA_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LD1LE_1RB0RG_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1LA_0RD1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1LD_1RB0RD_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE0LF_1RD1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13507_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE1RF_1RD1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13507_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1RA_0LE---_1LG1LF_0RG0LE_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
