(* SBC7_5167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5167_00 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_5167_01 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RF0LD_1LE0RA_1LB---_0RD1LG_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LF0RD_1RE0LA_1RB---_0LD1RG_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_5167_02 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RF0LD_1LE0RA_1LB1LG_0RD1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LF0RD_1RE0LA_1RB1RG_0LD1RE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5167_03 : ~halts (TM_from_str "1RB0RC_0LC1LF_---1RD_1LE0RA_1LF1LD_1RC0LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RF_---1LD_1RE0LA_1RF1RD_1LC0RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5167_04 : ~halts (TM_from_str "1RB0RC_0LC1LF_0RF0RD_0LE---_1RF0LB_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5167_05 : ~halts (TM_from_str "1RB0RC_0LC1LF_0RF1RD_1LE---_1RF0LB_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5167_06 : ~halts (TM_from_str "1RB0RC_0LC1LG_0LE1RD_0RE0RB_1LF1RA_0LA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5167_07 : ~halts (TM_from_str "1RB0RC_0LC1LG_0RD1RD_1LE0RF_1RD0LB_1RA1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5167_08 : ~halts (TM_from_str "1RB0RC_0LC1LG_0RE0LD_1LB1RD_1RF---_1LD0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_0LE0RD_1RB1LD_1LF---_1RD0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5167_09 : ~halts (TM_from_str "1RB0RC_0LC1LG_0RE0LD_1LB1RD_1RF---_1RD0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_0LE0RD_1RB1LD_1LF---_1LD0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5167_10 : ~halts (TM_from_str "1RB0RC_0LC1LG_0RF1RD_1LE---_1RA0LB_1LA0RE_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5167_11 : ~halts (TM_from_str "1RB0RC_0LC1LG_1LE0LD_1LB1RF_0RF0RD_0RA1RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5167_12 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE0LD_0RC1LF_1LD1RD_0LD1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LE0RD_0LC1RF_1RD1LD_0RD1RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5167_13 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE1LD_0LE1LB_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LE1RD_0RE1RB_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5167_14 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE1LD_0LE1LC_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LE1RD_0RE1RC_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
