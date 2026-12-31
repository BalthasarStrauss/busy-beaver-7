(* SBC7_9263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9263_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1RB_1LF0RD_1LA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1LB_1RF0LD_1RA0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9263_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_1RA---_0LF0LA_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_1LA---_0RF0RA_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9263_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RC_0LE1LF_1RA0LD_1LA0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LC_0RE1RF_1LA0RD_1RA0LD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9263_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RC_0LE1LF_1RA0LD_1LA1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LC_0RE1RF_1LA0RD_1RA1RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9263_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_0RE0LB_1LF1LB_0LA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_0LE0RB_1RF1RB_0RA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9263_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1LA1LB_1LF1LB_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_1RA1RB_1RF1RB_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_9263_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_0RG1RA_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9263_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_1RB1RA_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9263_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_1RB1RF_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9263_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_1LA---_1LF1LB_0LA0LD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LE_1RA---_1RF1RB_0RA0RD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9263_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_1LA---_1LF1LB_0LA0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LE_1RA---_1RF1RB_0RA0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9263_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_1LD1LE_1LF1LB_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LE_1RD1RE_1RF1RB_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9263_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA---_0LA1LB_1RB0LA_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9263_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA---_0LA1LB_1RB1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9263_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA---_0LF1LB_1RB1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
