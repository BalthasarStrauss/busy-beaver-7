(* SBC7_3891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3891_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE1LF_0LD0LA_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE1RF_0RD0RA_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3891_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE1LF_0LD0LA_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE1RF_0RD0RA_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3891_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RF_1LE---_0LA0LD_1LD1RG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LF_1RE---_0RA0RD_1RD1LG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3891_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RF_1LE1RG_0LA0LD_1LD1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LF_1RE1LG_0RA0RD_1RD1LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3891_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_0LE1RA_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3891_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_0LE1RA_1RD0LF_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_3891_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE0LF_---1RC_1RA1LG_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3891_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_0LE0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_0RE0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3891_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_0LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_0RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3891_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_0LE1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_0RE1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3891_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_0LE1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_0RE1LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3891_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1LE0RG_1LA0LE_0LE1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RG_1RE0LG_1RA0RE_0RE1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3891_12 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0LG_1RE0LF_1LA0LC_1LE0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD0RG_1LE0RF_1RA0RC_1RE0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3891_13 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0RA_1RE0LD_1LF0LG_1RC0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3891_14 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0RA_1RE0LG_1LF0LF_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
