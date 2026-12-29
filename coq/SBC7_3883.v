(* SBC7_3883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3883_00 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RB_0RE1LG_1RC1LF_0LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD1LB_0LE1RG_1LC1RF_0RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3883_01 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RE_0LE0RA_1RB1RF_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_02 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RF_1RE---_1LE0LA_0RG1RD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_03 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_04 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RG_1LE---_0LA0RB_0RD1RF_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_05 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RG_1LE---_0LA0RB_0RD1RF_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3883_06 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RG_1LE---_1LA0RA_0LD1RB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD1LG_1RE---_1RA0LA_0RD1LB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_07 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LC0RD_1RE1LA_1LA1RC_1LD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_0RC0LD_1LE1RA_1RA1LC_1RD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_08 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0RB0LA_0RD1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_09 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0RB0LA_1RD1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_10 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0RB0LA_1RD1RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_11 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RF_1LE0RB_0LA0LA_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3883_12 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RF_1LE0RB_0LA0RA_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3883_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0LE_1RE0RC_1LA1RB_1LB0RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3883_14 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD0LD_1RE---_0RB1LA_1LE0LD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RD0RD_1LE---_0LB1RA_1RE0RD_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
