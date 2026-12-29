(* SBC7_2681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_00 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_0RG1LF_0LE0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_0LG1RF_0RE0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_01 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_1RG1LF_0LE0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_02 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_1RG1LF_0LE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_03 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_1RG1LF_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_04 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_1RG1LF_0LE0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2681_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2681_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD0RE_1RE1LG_0RF---_1LG1RB_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2681_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2681_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1LF_1LE0RA_0LA1LE_0RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_0RD1RF_1RE0LA_0RA1RE_0LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1RE_1LA1LD_---0RF_0RA0RG_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2681_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1RE_1LA1LD_---0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2681_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RD_0RF0LE_0RB0LF_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2681_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RD_0RF0LE_1LD0LF_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2681_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LB1LF_0LE0LA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RB1RF_0RE0RA_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2681_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LB1LF_0LE0LA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RB1RF_0RE0RA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
