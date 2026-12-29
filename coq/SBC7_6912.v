(* SBC7_6912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6912_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1LE0LD_1RF0LD_1RC0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6912_01 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RE0LD_0LF0RB_1LD0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6912_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RF0LE_1LD0LC_0RF0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6912_03 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RF0LE_1LD0LC_1RC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6912_04 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RF0LE_1LD0LE_0RF0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6912_05 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RF0LE_1LD0LE_1RC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6912_06 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RG_0LF0LE_1LA0LE_---0LA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LG_0RF0RE_1RA0RE_---0RA_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6912_07 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RG_1LA0LE_---0LD_0LF0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LG_1RA0RE_---0RD_0RF0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6912_08 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RG_1LA0LE_---0LD_0RA0LA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LG_1RA0RE_---0RD_0LA0RA_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6912_09 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RG_1LA0LE_0LF0LD_---0LA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LG_1RA0RE_0RF0RD_---0RA_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6912_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RE_1LB0LD_0RB0RG_0LA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LE_1RB0RD_0LB0LG_0RA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6912_11 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LD_0RE0LD_1LF1RA_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6912_12 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LD_0RE0LD_1LF1RA_0LC1LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6912_13 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LD_0RE1RF_1LF1RA_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6912_14 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LD_0RE1RF_1LF1RA_0LC1LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
