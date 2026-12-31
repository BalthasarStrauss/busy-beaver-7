(* SBC7_16601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16601_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_1LF0RA_0RC0LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16601_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_1LF0RG_0RC0LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16601_02 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LE0LD_1LC0RG_1LF0RB_1RA---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16601_03 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LE0LD_1LC0RG_1LF0RD_1RA---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16601_04 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RA0LC_1RE0RG_1LF1RE_1RA0LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat E D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16601_05 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE0LD_1LC0RF_1RA1RF_0LA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16601_06 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE1RB_1LC0RE_1LG0LF_1LC0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16601_07 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_1RA0RE_1RG0LB_1RE1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16601_08 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LD_0RE0LA_0LC1RF_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16601_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1LG1RE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_16601_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0RG_1RF1LE_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16601_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE0RF_1RA0LG_0LF1RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_16601_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD0LD_1LE1LG_1LF0LG_0RA---_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD0RD_1RE1RG_1RF0RG_0LA---_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_16601_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LF1LD_1LA0RG_1RA1RF_0LG0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_16601_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RE1LD_1LA0RG_1RA1RF_0LG0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
