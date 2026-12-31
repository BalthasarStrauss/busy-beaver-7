(* SBC7_14445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1000 d1=1100 d1a=11 *)
Lemma sbc7_14445_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_0RG1LE_---0LA_1LD1RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_0LG1RE_---0RA_1RD1LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1] [0] [1;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14445_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RG_1RA0LE_0LD1RF_1LD---_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14445_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1LB_1LE---_---1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1RB_1RE---_---1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_14445_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0LF_1RE0LB_0LC1LE_1LA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_0LD0RF_1LE0RB_0RC1RE_1RA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14445_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0RD_1LE1RA_1LF---_1RC0LA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_05 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RE_1RF1RA_0LC---_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_06 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1LC---_---1RA_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_07 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1LC0LG_---1RA_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1LC0RB_---1RA_1LE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_09 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1LC1LA_---1RA_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_10 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1LC1LB_---1RA_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1LE1RC_---1RA_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14445_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LC_0LE1RF_1RD1LC_---1RA_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_14445_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RE_1RE0LF_1LF1LB_0LA0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_0LD1LE_1LE0RF_1RF1RB_0RA0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14445_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_0LA0LE_1LC0RA_0LD0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RF_0RA0RE_1RC0LA_0RD0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
