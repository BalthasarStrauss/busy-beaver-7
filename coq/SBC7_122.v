(* SBC7_122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_122_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RA_1LE0LF_0RF0LF_0LD1LB_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_122_01 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RD_1LE1RB_0LF0LF_1RA0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LD_1RE1LB_0RF0RF_1LA0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_122_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1RG1LG_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_122_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RD_0RB0LE_1LF1LA_0LG0LG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LD_0LB0RE_1RF1RA_0RG0RG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_122_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LG_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_122_05 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RF_1LD0LE_1RA1LD_1RG0RC_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_122_06 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0RF_0RF0LE_0LG1LA_1LE0RE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0LF_0LF0RE_0RG1RA_1RE0LE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_122_07 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0RG_1LC0LE_1LF0LC_1RG0LD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_122_08 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110010 d1a=1 *)
Lemma sbc7_122_09 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1RG_1LE0LD_0LF0RG_1RA0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_122_10 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0RD_0RE1RC_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_122_11 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_122_12 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LE_1LE1LF_0LF0RF_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_122_13 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0RC_0RE0LF_1LA1RA_0LB0LG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_122_14 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0RC_0RE0LG_1LF1RA_1RB0LD_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.
