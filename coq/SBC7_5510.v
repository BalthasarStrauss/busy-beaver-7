(* SBC7_5510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_00 : ~halts (TM_from_str "1RB0RD_0LC0LC_1RE1LD_0LB1RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_01 : ~halts (TM_from_str "1RB0RD_0LC0LC_1RE1LD_0LB1RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0110 d1=0101 d1a=0101 *)
Lemma sbc7_5510_02 : ~halts (TM_from_str "1RB0RD_0LC0LD_1LE0RD_1LB1RG_0LF0LE_1RG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RD_1RE0LD_1RB1LG_0RF0RE_1LG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5510_03 : ~halts (TM_from_str "1RB0RD_0LC0LD_1RD1LB_0RE1LG_1RF1RC_1RB0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_04 : ~halts (TM_from_str "1RB0RD_0LC0LD_1RE1LD_0LB1RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_05 : ~halts (TM_from_str "1RB0RD_0LC0LD_1RE1LD_0LB1RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5510_06 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LA0RD_1RE---_1LF0RA_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RA0LD_1LE---_1RF0LA_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5510_07 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1LG_0LB---_0RD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1RG_0RB---_0LD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_08 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0LG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0RG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_09 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LD_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_10 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD1LF_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD1RF_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_11 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD1RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD1LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_12 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5510_13 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LF1LD_1LE1RG_0LB---_1LG0RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RF1RD_1RE1LG_0RB---_1RG0LD_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5510_14 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LG0RD_1RE0LC_1LF0RA_1LD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RG0LD_1LE0RC_1RF0LA_1RD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
