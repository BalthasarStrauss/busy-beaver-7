(* SBC7_17180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17180_00 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LE0RD_0RA0LB_1RD0LG_0RC---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17180_01 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RF0LD_1RA0LA_1RC0RE_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17180_02 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LD_0RA0LE_0LC1LE_0RG---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17180_03 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_0LE0LB_1RC0LA_0RE0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17180_04 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_0LE0LB_1RC0LA_0RE0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17180_05 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_0LE0LG_1RC0LA_0RE0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17180_06 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_0LE0LG_1RC0LA_0RE0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17180_07 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0LD_0RE0LA_0LC0RA_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17180_08 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RD0LD_1LE0RA_1LC0LG_0LD0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RF_1LD0RD_1RE0LA_1RC0RG_0RD0LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17180_09 : ~halts (TM_from_str "1RB1RF_1LC0LG_---0LD_1RE1LB_1RA1RF_1RB0RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_17180_10 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_0RE1RD_0RA0LB_1RB---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_17180_11 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_0RE1RD_0RA0LB_1RB---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17180_12 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LE0LD_0LE---_1RF1LG_0RA1LB_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_0RE0RD_0RE---_1LF1RG_0LA1RB_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17180_13 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LG0LD_0RE0LB_1RA0LF_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17180_14 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LG0LD_0RE1LA_1RA0LF_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
