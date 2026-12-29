(* SBC7_4149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4149_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF0RA_1LA1LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF0LA_1RA1RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4149_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF0RA_1LA1LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF0LA_1RA1RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4149_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE0RA_1LF---_1LA1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE0LA_1RF---_1RA1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4149_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LG_0RE1LE_1LG1RB_0RD---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RG_0LE1RE_1RG1LB_0LD---_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_1LE1LE_0LD0LA_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_1RE1RE_0RD0RA_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_1LE1LE_0LD0LA_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_1RE1RE_0RD0RA_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_1LE1LE_0LD0LA_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_1RE1RE_0RD0RA_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4149_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RG_1LA1RE_0RF1LE_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=111111 d1a=1111 *)
Lemma sbc7_4149_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RG_1RA0LE_1RD1LC_---1RE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4149_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RG_1RE1LD_0LB1RA_---0LD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4149_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RA_0RG1LE_---1LF_1RB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LA_0LG1RE_---1RF_1LB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LB1LE_0RA0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RB1RE_0LA0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LB1LE_0RA0LD_1LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RB1RE_0LA0RD_1RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LB1LE_0RA0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RB1RE_0LA0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4149_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
