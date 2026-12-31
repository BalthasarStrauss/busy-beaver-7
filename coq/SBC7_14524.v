(* SBC7_14524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14524_00 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_1RA1LE_1RB0LC_0LE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14524_01 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD0LF_1LE---_1RA0RC_0LG1RF_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=00110 d1=01110 d1a=01 *)
Lemma sbc7_14524_02 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RG_0LE0LD_1LB1RF_1LD---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A E [0] [0] [0;0;1] [0] [0;0;1;1;0] [0;1;1;1;0] [0;0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14524_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LC1LD_1RA0LE_0LB0RD_1LE0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_0RC1RD_1LA0RE_0RB0LD_1RE0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14524_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LC1LD_1RA0LE_0LB0RD_1LE0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_0RC1RD_1LA0RE_0RB0LD_1RE0LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14524_05 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LC1LD_1RA0LE_0LB0RD_1LE0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_0RC1RD_1LA0RE_0RB0LD_1RE0LG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14524_06 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LC1LD_1RA0LE_0LB0RD_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_0RC1RD_1LA0RE_0RB0LD_1RE1LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14524_07 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1LE---_1RF0RG_0RA0LC_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=00110 d1=01110 d1a=01 *)
Lemma sbc7_14524_08 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0RD_0RA1RE_0LF0LE_1LB1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A F [0] [0] [0;0;1] [0] [0;0;1;1;0] [0;1;1;1;0] [0;0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14524_09 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC1LD_1RB0LE_0LB1LG_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RC1RD_1LB0RE_0RB1RG_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14524_10 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC1LD_1RB0LE_0LB1LG_1LE1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RC1RD_1LB0RE_0RB1RG_1RE1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14524_11 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0LF_1RE0RA_0LC---_1LC0LG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14524_12 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD---_0RF0LE_0RG0LF_1LA0RE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14524_13 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0RF_---1LE_1RA0LF_0LB0RE_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD0LF_---1RE_1LA0RF_0RB0LE_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14524_14 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0RF_---1LE_1RA0LF_0LB0RE_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD0LF_---1RE_1LA0RF_0RB0LE_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
