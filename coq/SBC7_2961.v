(* SBC7_2961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2961_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RB_0LE0RA_1RF0RC_1LF1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LB_0RE0LA_1LF0LC_1RF1RA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2961_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RC_0LE1LA_0RF0LC_1RB---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LC_0RE1RA_0LF0RC_1LB---_1LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2961_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RE_0LA1LD_1RG1RF_---0LB_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2961_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RE_0LA1LD_1RG1RF_---0LB_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2961_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RE_0LA1LD_1RG1RF_---1LB_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_2961_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RE_1LF0RE_0RA1LF_0LA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_2961_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RG_---0LE_1RB0LF_1LE1LA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LG_---0RE_1LB0RF_1RE1RA_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_2961_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RG_---0LE_1RB0LF_1LE1LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LG_---0RE_1LB0RF_1RE1RA_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_2961_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RG_---0LE_1RB0LF_1LE1LA_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LG_---0RE_1LB0RF_1RE1RA_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_2961_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RG_---0LE_1RB0LF_1LE1LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LG_---0RE_1LB0RF_1RE1RA_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2961_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LA_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2961_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LB_1RE0LF_1LA0RA_1LD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2961_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2961_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LE_1LC0RA_1LC1LF_0RC1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2961_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
