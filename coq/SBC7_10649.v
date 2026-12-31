(* SBC7_10649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10649_00 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE---_1RB0LB_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10649_01 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE---_1RB0LB_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10649_02 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE0RB_1RB0LB_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10649_03 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE0RB_1RB0LB_0RD1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10649_04 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10649_05 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE0RB_1RB1LD_0RD1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10649_06 : ~halts (TM_from_str "1RB1RB_0RC0LG_1RD0RC_1RE0RA_1LF0LB_1RC1LA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10649_07 : ~halts (TM_from_str "1RB1RB_0RC0LG_1RD0RF_1RE1RF_1LC---_1RA1LA_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10649_08 : ~halts (TM_from_str "1RB1RB_0RC0LG_1RD1RF_1RE1RF_0LF---_1RA1LB_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10649_09 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0RG_1LE---_0LF0LB_1LB0LC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0LG_1RE---_0RF0RB_1RB0RC_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10649_10 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0RG_1LE---_0LF1LD_1LB0LC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0LG_1RE---_0RF1RD_1RB0RC_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10649_11 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LA_0LE0LE_1LB0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RA_0RE0RE_1RB0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10649_12 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LA_0LE0RG_1LB0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RA_0RE0LG_1RB0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_10649_13 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LE_0LF0LC_0RB1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RE_0RF0RC_0LB1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10649_14 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LE_0LF1LC_0RB1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RE_0RF1RC_0LB1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
