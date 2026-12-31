(* SBC7_16298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16298_00 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RA_0RE1LG_0LF0RC_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16298_01 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RA_1LC0RE_0LF0RC_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B A [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16298_02 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RF_1LE1RB_0LA1LC_0RD0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_03 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RC_0LA1LB_1LG0LF_0RE0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LC_0RA1RB_1RG0RF_0LE0RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16298_04 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RE_0LC---_1LF0RG_1LB0LF_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LE_0RC---_1RF0LG_1RB0RF_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16298_05 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LF_1LB1RE_0RG0LA_---0LB_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16298_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LF_1LB1RE_0RG0LA_---0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16298_07 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RG_1RE0RB_1LF0LA_0LB1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_16298_08 : ~halts (TM_from_str "1RB1LE_1RC0LC_0LD1RF_1LE1RD_---0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_09 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD0LC_1LE1RF_0LB0RF_1RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_10 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD0LC_1LE1RF_0LB0RG_1RA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_11 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1LF_1LE0LF_0LB0RG_0RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_12 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1LF_1LE1RG_0LB0RC_0RA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_13 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1LF_1LE1RG_0LB0RC_0RA---_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16298_14 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RE_1LE1RF_0LB---_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
