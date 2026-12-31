(* SBC7_17250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17250_00 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RB_1RF0RD_1RA1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17250_01 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RF_1RF0RD_1LD1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17250_02 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RF_1RF0RD_1RA0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17250_03 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RF_1RF0RD_1RA1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17250_04 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RC1RD_0RE---_1LF0RA_0LG0RE_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17250_05 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RA1LD_1LB1LE_0LC0LF_1RC---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LC_0LA1RD_1RB1RE_0RC0RF_1LC---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17250_06 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RA1LD_1LB1LE_0LC0LF_1RC---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LC_0LA1RD_1RB1RE_0RC0RF_1LC---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17250_07 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RA1LD_1LB1LE_0LC1LF_1RG---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LC_0LA1RD_1RB1RE_0RC1RF_1LG---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17250_08 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RA1LD_1LB1LE_0LC1LF_1RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LC_0LA1RD_1RB1RE_0RC1RF_1LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17250_09 : ~halts (TM_from_str "1RB1RG_0LC1RC_1LF0RD_0RE0RA_1LD1RC_1LA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17250_10 : ~halts (TM_from_str "1RB1RG_0LC1RD_---1LA_0RE1RB_0LF0RA_1RG1LG_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17250_11 : ~halts (TM_from_str "1RB1RG_0LC1RD_0RA0LD_1RE0RF_1LF---_0RC0LG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17250_12 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA0RB_0RE0LD_1RF1RA_1LG---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17250_13 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LE0RD_1LB0RA_1RF0LA_---1RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17250_14 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LE0RD_1LB0RA_1RF0LC_---1RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
