(* SBC7_1817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1817_00 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RG0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LG0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1817_01 : ~halts (TM_from_str "1RB0LC_0LC0RA_0RE0RD_1RE0LB_0LF0RA_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_0LE0LD_1LE0RB_0RF0LA_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1817_02 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LD0RD_1RE0LB_0LE1LF_1LG1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RD0LD_1LE0RB_0RE1RF_1RG1LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1817_03 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LD0RD_1RE0LB_0LF0RA_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RD0LD_1LE0RB_0RF0LA_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1817_04 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LD0RD_1RE0LB_0LF0RA_1LG1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RD0LD_1LE0RB_0RF0LA_1RG1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1817_05 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_0RE0LB_1LC1LA_0LG0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_0LE0RB_1RC1RA_0RG0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1817_06 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LG0RD_1RE---_0LE1LF_1LC1RB_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RG0LD_1LE---_0RE1RF_1RC1LB_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1817_07 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LG0RD_1RE---_0LF0RA_1LC1LF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RG0LD_1LE---_0RF0LA_1RC1RF_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1817_08 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD0RC_1LE0RA_1LA0LF_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1LD0LC_1RE0LA_1RA0RF_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1817_09 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD0RC_1LE0RA_1LA0LF_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1LD0LC_1RE0LA_1RA0RF_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1817_10 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD0RC_1LE0RA_1LA0LF_0LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1LD0LC_1RE0LA_1RA0RF_0RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1817_11 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD0RC_1LE0RA_1LA0LF_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1LD0LC_1RE0LA_1RA0RF_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1817_12 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RF1LD_0RE---_0LG0RC_1LG0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1LF1RD_0LE---_0RG0LC_1RG0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1817_13 : ~halts (TM_from_str "1RB0LC_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG0RE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1817_14 : ~halts (TM_from_str "1RB0LC_0LC0RB_0RF1LD_0LE1RF_1LB---_0RG0RE_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
