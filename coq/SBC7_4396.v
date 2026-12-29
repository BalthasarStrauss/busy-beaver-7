(* SBC7_4396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_4396_00 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1RB_1LE0LA_0LF0LF_1LB1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1LB_1RE0RA_0RF0RF_1RB1RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=01 d1a=1 *)
Lemma sbc7_4396_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD---_0RE0RC_1LA0RD_1RE0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0] [0;1] [0;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_4396_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1RA_1LE---_1LF0LF_0LA1LE_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1LA_1RE---_1RF0RF_0RA1RE_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=01 d1a=1 *)
Lemma sbc7_4396_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD---_0RE0RC_1LA0RD_1RE0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0] [0;1] [0;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4396_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LC_0LE0RC_1LA1LC_0RG---_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RC_0RE0LC_1RA1RC_0LG---_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4396_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RA_0LE0LG_0RA0LC_1RC---_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4396_06 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RB_1LE0LA_0LF0LF_1RB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LB_1RE0RA_0RF0RF_1LB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4396_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE0RB_1RB1LA_0LE---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE0LB_1LB1RA_0RE---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4396_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RF_0LE---_1RB1LA_0LE0RB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LF_0RE---_1LB1RA_0RE0LB_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4396_09 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4396_10 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RF_0LE0LC_1RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4396_11 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_0LE0LD_1LA1LF_0RC1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_0RE0RD_1RA1RF_0LC1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4396_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4396_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4396_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
