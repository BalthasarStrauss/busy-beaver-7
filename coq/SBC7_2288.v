(* SBC7_2288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2288_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RD1RC_0LE0LF_0RB1LC_1LA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2288_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RE1LD_1LE1LC_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0LE1RD_1RE1RC_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2288_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA0LD_0LE1LA_0RF0RD_0RB---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2288_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1RD_0RF1RE_1LA0RA_1RE1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LA0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RA0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RA0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_08 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LG0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RG0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2288_11 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD1RC_0LF1LE_0RA0LD_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD1LC_0RF1RE_0LA0RD_1RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_2288_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0RD_0LF0RC_0LD0RA_1RA1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0LD_0RF0LC_0RD0LA_1LA1RB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2288_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1RD_---0LA_1RF0LB_1LA0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE1LD_---0RA_1LF0RB_1RA0LG_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2288_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1RD_---0LA_1RF0LB_1LA0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE1LD_---0RA_1LF0RB_1RA0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
