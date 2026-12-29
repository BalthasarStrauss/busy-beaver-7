(* SBC7_7405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7405_00 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD1LB_0RE1RA_1RC1RF_1LA0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD1RB_0LE1LA_1LC1LF_1RA0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7405_01 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD1RE_1RE1LF_0RF0RG_1LB0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LA_0RD1LE_1LE1RF_0LF0LG_1RB0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7405_02 : ~halts (TM_from_str "1RB1LC_0LA1RA_0RD0LG_1LE0RE_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LA_0LD0RG_1RE0LE_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7405_03 : ~halts (TM_from_str "1RB1LC_0LA1RA_0RD0LG_1LE0RE_0LF1RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LA_0LD0RG_1RE0LE_0RF1LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7405_04 : ~halts (TM_from_str "1RB1LC_0LA1RB_0RD0LG_1LE0RE_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_0LD0RG_1RE0LE_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7405_05 : ~halts (TM_from_str "1RB1LC_0LA1RB_0RD0LG_1LE0RE_0LF1RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_0LD0RG_1RE0LE_0RF1LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7405_06 : ~halts (TM_from_str "1RB1LC_0LA1RB_0RD0RB_1LG0LE_0RF---_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_0LD0LB_1RG0RE_0LF---_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7405_07 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0LC_0RE0LE_1LF1LA_0LG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7405_08 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RB_1LE1RC_0LF0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LB_1RE1LC_0RF0RG_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7405_09 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RB_1LF1LE_0RB---_0LG0LF_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LB_1RF1RE_0LB---_0RG0RF_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7405_10 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RB_1LF1LE_1RA---_0LG0LF_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LB_1RF1RE_1LA---_0RG0RF_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7405_11 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RB_1LG0LE_0RF---_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LB_1RG0RE_0LF---_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7405_12 : ~halts (TM_from_str "1RB1LC_0LA1RC_1RD0LG_1LG1RE_0RF---_0RD1RF_1RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7405_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1RE0RG_1RB0RF_0RB0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7405_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1RE0RG_1RB0RF_0RB1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
