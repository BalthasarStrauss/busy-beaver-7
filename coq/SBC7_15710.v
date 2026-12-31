(* SBC7_15710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15710_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0LG_1LE0LB_0RG1LF_0LA---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0RG_1RE0RB_0LG1RF_0RA---_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15710_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RG_1LE1RD_0LA1LF_1RE1LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LG_1RE1LD_0RA1RF_1LE1RB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15710_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1LC_1LE0LF_0RD1LF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1RC_1RE0RF_0LD1RF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15710_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1LC_1LE0LG_0RD1LF_0LA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1RC_1RE0RG_0LD1RF_0RA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15710_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RA_0LA1LA_0LB0RF_0RG---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15710_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RA_1RE0LB_1RF0RG_1LA---_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15710_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RB_1LE0LF_0RD1LF_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LB_1RE0RF_0LD1RF_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15710_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RB_1LE0LF_0RD1LF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LB_1RE0RF_0LD1RF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15710_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RE_0LA0LD_0RF---_1RG0RB_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_15710_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RF_1LB0LA_0LF0LG_0RA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LF_1RB0RA_0RF0RG_0LA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_15710_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RF_1LB0LA_0LF0LG_0RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LF_1RB0RA_0RF0RG_0LA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15710_11 : ~halts (TM_from_str "1RB1LD_0RC0LF_0LD1RE_1LC0LF_0RD1RE_0RA1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [1] [1] [0;1] [1] [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15710_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD---_1LE0RG_1LF0RG_0RF0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD---_1RE0LG_1RF0LG_0LF0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15710_13 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD---_1LE0RG_1LF1RA_0RF0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD---_1RE0LG_1RF1LA_0LF0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15710_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD0LA_1LD1LE_0RF0LG_1LB0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD0RA_1RD1RE_0LF0RG_1RB0RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
