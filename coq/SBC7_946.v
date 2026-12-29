(* SBC7_946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_946_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LB0LE_1LF1LD_1LA1LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RB0RE_1RF1RD_1RA1RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_946_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LB0LE_1LF1LD_1LA1RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RB0RE_1RF1RD_1RA1LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_946_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LD0LE_1RB1LF_0LB1LA_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RD0RE_1LB1RF_0RB1RA_1LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_946_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_1RB0LE_1RB1LF_0LB1LA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_1LB0RE_1LB1RF_0RB1RA_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_946_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_1RC0LE_1RD1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_1LC0RE_1LD1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_946_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0RB0LE_1RB0LF_1LE0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0LB0RE_1LB0RF_1RE0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_946_06 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0RB0LE_1RB0LF_1LE1LD_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0LB0RE_1LB0RF_1RE1RD_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_946_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0RB0LE_1RB0LF_1LE1LD_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0LB0RE_1LB0RF_1RE1RD_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_946_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1LA1LE_1LF1RE_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1RA1RE_1RF1LE_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_946_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RE1LD_---0RF_1RA0LF_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_946_10 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RE1LD_0LF0RF_1RA0LD_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_946_11 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RE1LD_1RA0RF_0LD0LE_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_946_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RE1LD_1RA0RF_0LD0LF_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_946_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RE1LD_1RA0RF_1RA0LE_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_946_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RF0LE_1LB0RD_1LE1RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_0LF0RE_1RB0LD_1RE1LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
