(* SBC7_20250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20250_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LB1RD_1RG1LC_0RA0LE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LC_1RB0RG_0RA0LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LC_1RB0RG_0RA1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LC_1RB1RG_0RA0LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LC_1RB1RG_0RA1LE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1RD_1RB0RG_0RA0LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20250_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1RD_1RB0RG_0RA1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20250_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20250_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA1LD_0RD0LB_1RE0RC_0RG1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20250_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA1LD_1RC0LB_0LE0RA_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_20250_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RB0LD_0LE1LD_0RB0RG_0RA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20250_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RB1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LB1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20250_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD0LC_0RE1LA_0LB1RE_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
