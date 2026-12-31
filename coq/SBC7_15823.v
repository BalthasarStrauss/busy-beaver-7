(* SBC7_15823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15823_00 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LD0RA_0LG0RE_---0RF_0LD0RD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RD_1RD0LA_0RG0LE_---0LF_0RD0LD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15823_01 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LD0RG_1RE0LD_1RF0LA_0RE1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15823_02 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1LC_1LE1RF_0LA0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15823_03 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1LC_1LE1RF_0LB0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15823_04 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1LC_1LE1RF_0LG0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15823_05 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1LC_1LE1RF_1RB0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15823_06 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1LC_1LE1RF_1RD0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15823_07 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA---_1RF0RE_0RC0LB_1LD1RG_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15823_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LD_0LF0LC_---1RF_0LG0RA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0RD_0RF0RC_---1LF_0RG0LA_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15823_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RC_---0RB_0LF0LA_1LG0LE_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LC_---0LB_0RF0RA_1RG0RE_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15823_10 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RE1LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15823_11 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LD0RF_1RE1LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15823_12 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LF0RC_0RD0RG_1LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15823_13 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LF0RC_0RD0RG_1LC0RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15823_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0RB0RC_0RD0RG_0LG---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
