(* SBC7_12323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12323_00 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0LG_0LE0LD_1RG1LF_0LD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD0RG_0RE0RD_1LG1RF_0RD0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12323_01 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12323_02 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RB_0LE0LD_1RG1LF_0LD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD1LB_0RE0RD_1LG1RF_0RD0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12323_03 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12323_04 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RF_0LE0RB_1RB0LB_0RD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12323_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RF_0LE0RG_1RB0LB_0RD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12323_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12323_07 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12323_08 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12323_09 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12323_10 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12323_11 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12323_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1RF0LC_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=1 *)
Lemma sbc7_12323_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LB1RD_1LE0RE_1RA0LF_0LE0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12323_14 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LE---_0RC0RF_1RC0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
