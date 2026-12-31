(* SBC7_9718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_00 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LE1RD_0RC1LF_0LA---_0LG0RB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1RE1LD_0LC1RF_0RA---_0RG0LB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_01 : ~halts (TM_from_str "1RB1LF_0LC1LG_1RD1LB_0RE0LA_1RA1RF_0RB0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_02 : ~halts (TM_from_str "1RB1LF_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_03 : ~halts (TM_from_str "1RB1LF_0LC1LG_1RE1LD_0LE1RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1LE1RD_0RE1LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_04 : ~halts (TM_from_str "1RB1LF_0LC1LG_1RG1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1LG1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_05 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_06 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_07 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_08 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RF0LD_0LE0LG_1RC1LB_1LD0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LF0RD_0RE0RG_1LC1RB_1RD0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9718_09 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RF0LD_0LE0RE_1RC1LB_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LF0RD_0RE0LE_1LC1RB_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_10 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_11 : ~halts (TM_from_str "1RB1LF_0LC1RA_1LE0LD_0LE---_1RF1LB_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_1RE0RD_0RE---_1LF1RB_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_12 : ~halts (TM_from_str "1RB1LF_0LC1RA_1LE1RD_0RC1LB_0LA---_0LG0RC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_1RE1LD_0LC1RB_0RA---_0RG0LC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9718_13 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LD_0RE1LB_1LB1RC_0RE0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9718_14 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD1LB_0RE0LF_1LB1RC_---0RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
