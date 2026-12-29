(* SBC7_4570.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4570) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4570_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0RB_1RC1LE_---0LF_1LA1LC_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RB0LB_1LC1RE_---0RF_1RA1RC_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4570_01 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0RE_0RA0RE_0LF0RB_1LA---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4570_02 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0RF_0RB0LE_---1RF_1RG1LA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4570_03 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB1LA_0RA0RE_0LF0RB_1LA---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4570_04 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB1LB_0RA0RE_0LF0RB_1LA---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_4570_05 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC0RB_1LE0RA_---0LF_0LA0LD_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_4570_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC0RB_1LE0RA_---0LF_0LA0LD_0LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_4570_07 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC0RB_1LE0RA_0LA0LF_0LA---_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_4570_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC0RB_1LE0RA_1LF0LF_0LA---_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4570_09 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC1LD_1LF0LE_0RD0RA_1LA---_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RC1RD_1RF0RE_0LD0LA_1RA---_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4570_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RE_0RA0LD_0LF0RB_1LA---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4570_11 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RE_0RA1RC_0LF0RB_1LA---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4570_12 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RF_1RB0LE_1LA1LC_0RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4570_13 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4570_14 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RC_0LF1LE_1RA0LD_1LA0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LC_0RF1RE_1LA0RD_1RA0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
