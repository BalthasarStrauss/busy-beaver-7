(* SBC7_7238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7238_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1LG_0RF0LA_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7238_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7238_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7238_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA---_0RF0LF_1LB1RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7238_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA---_0RF0LF_1LB1RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7238_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA---_0RF0LF_1LD1RG_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7238_06 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA---_0RF0LF_1LD1RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7238_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA---_0RF0LF_1LD1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7238_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7238_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RF0LD_1LA---_0RF1RB_1LG1RB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1LF0RD_1RA---_0LF1LB_1RG1LB_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7238_10 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LG0RD_1RE---_1LB0RA_0RD1LB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_0RG0LD_1LE---_1RB0LA_0LD1RB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7238_11 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LG0RD_1RE1LB_1LB0RA_---1LB_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_0RG0LD_1LE1RB_1RB0LA_---1RB_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7238_12 : ~halts (TM_from_str "1RB1LB_0LC0RF_0RF0LD_0LE1LG_1RC1LB_1LD0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_0LF0RD_0RE1RG_1LC1RB_1RD0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7238_13 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0LE---_1RF1LB_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0RE---_1LF1RB_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7238_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_0LC1LC_1RG1RB_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_0RC1RC_1LG1LB_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
