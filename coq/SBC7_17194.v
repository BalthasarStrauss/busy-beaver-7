(* SBC7_17194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17194_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_0LC1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17194_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LC0LC_0LF0LA_0RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_0RC0RC_0RF0RA_0LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17194_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LC1LC_0LF0LA_0RG0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_0RC1RC_0RF0RA_0LG0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_17194_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA0LD_1LE0LB_0LB0LB_0RG---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LA0RD_1RE0RB_0RB0RB_0LG---_1LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17194_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA1LD_0RE1RB_0RG0LB_0LG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17194_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA1LD_0RE1RG_0RG0LB_0LC---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17194_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA1LD_1LE0RB_0LB1RG_0RD---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LA1RD_1RE0LB_0RB1LG_0LD---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17194_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_0RE1LG_1RA1RC_0RB---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17194_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC0LB_1RA0LB_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17194_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC0LB_1RA0LD_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17194_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LA0RG_1RA0RG_1RB1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17194_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LA1LC_1RA0LG_1RB1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17194_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LA1LC_1RA0RF_0LE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17194_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LA1LC_1RA0RF_0LE1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17194_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LA1LC_1RA0RG_0LE1RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
