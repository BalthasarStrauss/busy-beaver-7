(* SBC7_2592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2592_00 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1LG_0RF1LC_0LA1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1RG_0LF1RC_0RA1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2592_01 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1LG_1RB1LC_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1RG_1LB1RC_0RA1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2592_02 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1LG_1RB1LC_0LE1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1RG_1LB1RC_0RE1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_03 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1RG_0RF1LC_0LA1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1LG_0LF1RC_0RA1LB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_04 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1RG_1RB1LC_0LA1LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1LG_1LB1RC_0RA1RB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_05 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1RG_1RB1LC_0LA1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1LG_1LB1RC_0RA1LB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_06 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1RG_1RB1LC_0LE1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1LG_1LB1RC_0RE1LB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_07 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RG_0LE---_1RB1LF_1LG0RC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LG_0RE---_1LB1RF_1RG0LC_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_08 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RG_0LE---_1RB1LF_1LG0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LG_0RE---_1LB1RF_1RG0LG_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_09 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RG_0LE---_1RB1LF_1LG1LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LG_0RE---_1LB1RF_1RG1RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2592_10 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE0RG_1LB0LE_1RD---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE0LG_1RB0RE_1LD---_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_11 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RF_0LE1RB_1RB1LD_0RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2592_12 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RF_1RE0LE_0RC1LA_0RG---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2592_13 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RF_1RE0LE_0RC1LA_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2592_14 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RG_1RE0LF_---1LD_1RA1LC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1LG_1LE0RF_---1RD_1LA1RC_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
