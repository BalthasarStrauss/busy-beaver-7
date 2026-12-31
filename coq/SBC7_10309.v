(* SBC7_10309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10309_00 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RE_0LE0RF_1RA1LF_0LD0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10309_01 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RF_1LB---_1RC0RB_0RE0LA_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10309_02 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RF_1LB---_1RC0RB_0RE0LG_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10309_03 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RF_1RE0LA_0LB1LF_0RG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10309_04 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD0RG_1LE---_0RB0RF_0LA0LC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD0LG_1RE---_0LB0LF_0RA0RC_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10309_05 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD1RF_1LE0LB_0RC1LF_0RA0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD1LF_1RE0RB_0LC1RF_0LA0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10309_06 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD1RF_1LE0LE_0RC1LF_0RA0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD1LF_1RE0RE_0LC1RF_0LA0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10309_07 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD1RF_1RE1LB_0LD0LB_0RA0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD1LF_1LE1RB_0RD0RB_0LA0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10309_08 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LB_1LE1RF_1LA0RB_0RE0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10309_09 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LD_1LE1RB_0LF0RC_0LA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RD_1RE1LB_0RF0LC_0RA0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10309_10 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LD_1LE1RB_0LF0RC_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RD_1RE1LB_0RF0LC_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10309_11 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0RB_1RE1RA_1RF0LA_0LE---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10309_12 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0RB_1RE1RA_1RF0LA_0LE---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10309_13 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0RD_1LE1RF_1LA0RB_0RE0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_10309_14 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LB0RD_1LE1RF_1LA0RB_0RE0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1] [0;0;1] 15000%N. Qed.
