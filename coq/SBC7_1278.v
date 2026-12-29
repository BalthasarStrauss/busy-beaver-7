(* SBC7_1278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1278_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RA_0RE0RG_1RF1LF_0LA---_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RA_1RE0RF_1RG1LF_0RB0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RB_0LE0RA_1RB1LF_1LG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_1RG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RB_0LE0RA_1RB1LF_1RG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_1LG1LF_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RB_0LE0RE_1RB1LF_1LG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1LB_0RE0LE_1LB1RF_1RG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA0LE_0RF---_1RF0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA0LE_0RF0RG_1RE---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA0RE_---1LF_1RF0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA0RE_1RF0LE_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA0RE_1RF1LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1LE_0RF0RG_---1RE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_---0RF_1RA1LG_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1278_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_---0RF_1RG0RB_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
