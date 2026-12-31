(* SBC7_9091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9091_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LG_0RE0RB_1LF0RF_0LC1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1RG_0LE0LB_1RF0LF_0RC1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_9091_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA0RA_1LD0RB_1RG1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_0RA0LA_1RD0LB_1LG1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LA_0LA0RG_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LD_0LA0RG_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LD_0RD0RG_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9091_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LD_0RD1RG_---0RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9091_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0RE---_1LF0RG_0LA1RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_0LE---_1RF0LG_0RA1LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1RE0LA_0LA0LB_---0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1RE0LB_0LA1LF_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1RE1LF_0LA0LB_---0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9091_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RB_0LA0LG_1LF0LD_0RE1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LB_0RA0RG_1RF0RD_0LE1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9091_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RB_0LA1LG_1LF0LD_0RE1LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LB_0RA1RG_1RF0RD_0LE1RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RF_0LA---_0LA0LG_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RF_0LA---_0LA1RB_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9091_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RF_0LA---_0LA1RB_0RG0LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
