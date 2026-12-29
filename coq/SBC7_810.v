(* SBC7_810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_810_00 : ~halts (TM_from_str "1RB---_1LC1LE_0RD0LC_0LE0RA_1LF1RG_1RD0LE_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_810_01 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RC_1LA1RC_0LF0LB_1LD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LD1LC_1RA1LC_0RF0RB_1RD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_810_02 : ~halts (TM_from_str "1RB---_1LC1LE_0RE0LD_0LB1RA_0RG0LF_1RC0RC_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_810_03 : ~halts (TM_from_str "1RB---_1LC1LE_0RE0RD_0LB1RC_1LF0LA_0LG0LD_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LE0LD_0RB1LC_1RF0RA_0RG0RD_1LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_810_04 : ~halts (TM_from_str "1RB---_1LC1LE_0RE0RD_0LB1RC_1LF0LA_0LG0LD_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LE0LD_0RB1LC_1RF0RA_0RG0RD_1LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_810_05 : ~halts (TM_from_str "1RB---_1LC1LE_0RE0RD_0LB1RC_1LF0LA_0LG0LF_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LE0LD_0RB1LC_1RF0RA_0RG0RF_1LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_810_06 : ~halts (TM_from_str "1RB---_1LC1LE_0RE1LD_1LA0RE_1LF1RC_0LB0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LE1RD_1RA0LE_1RF1LC_0RB0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_810_07 : ~halts (TM_from_str "1RB---_1LC1LE_0RE1LD_1LA0RE_1LF1RC_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LE1RD_1RA0LE_1RF1LC_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_810_08 : ~halts (TM_from_str "1RB---_1LC1LE_0RE1LD_1LA0RE_1LF1RC_0LB1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LE1RD_1RA0LE_1RF1LC_0RB1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_810_09 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1LA0LE_1RC0LF_1LB0RG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LG0RD_1RA0RE_1LC0RF_1RB0LG_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_810_10 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1LA0LE_1RC0LF_1LB0RG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LG0RD_1RA0RE_1LC0RF_1RB0LG_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_810_11 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1LE1LB_0RF0RC_0RA0LB_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_810_12 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_---0RF_0LD1RC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_810_13 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_0RC0RF_0LD1RC_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_810_14 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_1RA0RF_0LD1RC_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
