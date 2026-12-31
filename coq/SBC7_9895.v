(* SBC7_9895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9895_00 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RA_0LE1LF_1RB1LD_0RC1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9895_01 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RA_0LE1LF_1RF1LD_0RC0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9895_02 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RA_0LE1LF_1RF1LD_0RC1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9895_03 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LG1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RG1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_9895_04 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD---_1LE0LD_1LA1LD_0LB0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD---_1RE0RD_1RA1RD_0RB0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_9895_05 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD---_1LE0LD_1LA1LD_0LB0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD---_1RE0RD_1RA1RD_0RB0LG_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_9895_06 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD---_1LE0LD_1LA1LD_1RD0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD---_1RE0RD_1RA1RD_1LD0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9895_07 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RB_1LE1RA_---0RA_0LG0LE_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9895_08 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RB_1LE1RA_---0RA_0LG0LE_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9895_09 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RB_1LE1RA_---0RA_0LG0LE_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9895_10 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RG_0LE---_1RG0LF_1LE1RB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9895_11 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0RG_0LE---_1RG0LF_1LE1RB_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9895_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD1LA_0LE---_0LA1RF_1LB1LC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_0RD1RA_0RE---_0RA1LF_1RB1RC_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9895_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0LB_1RE1RA_0LA0LA_1LE0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9895_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0LB_1RE1RA_0LA0LA_1LE1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
