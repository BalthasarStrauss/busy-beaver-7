(* SBC7_6672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6672_00 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0LD_1LE1LF_0LC1RF_0RA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF0RD_1RE1RF_0RC1LF_0LA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6672_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0LD_1LE1LF_0LC1RF_0RA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF0RD_1RE1RF_0RC1LF_0LA1RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6672_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0LD_1RA0LF_1RC0RE_1RB0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6672_03 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF1LD_1RE0LD_1LC0RF_0LF1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6672_04 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF1RD_0RF1LB_1LB1LB_---0RA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6672_05 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF1RD_0RF1LB_1RE1LB_---0RA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6672_06 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF1RD_1LB0LC_1LC1RC_0RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6672_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LE0LD_1LB1LE_0RA1RG_0LC1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RE0RD_1RB1RE_0LA1LG_0RC1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_6672_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LE1LD_1LB1LB_1RA---_0LD0RE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RE1RD_1RB1RB_1LA---_0RD0LE_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_6672_09 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD0LC_0LE1RC_1RF0LA_0RA0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD0RC_0RE1LC_1LF0RA_0LA0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6672_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD1RC_1RE0LC_---0RF_1RA1LA_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6672_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD1RC_1RE0LC_---0RF_1RA1RA_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6672_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LE1RD_---0RB_1RA0LF_1LC1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6672_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LE1RD_0LB0RB_1RA0LF_0RD1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6672_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LE1RD_0RD0RB_1RA0LF_1LC1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
