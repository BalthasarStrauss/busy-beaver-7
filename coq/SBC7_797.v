(* SBC7_797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_797_00 : ~halts (TM_from_str "1RB---_1LC1LC_0LA0LD_0LE1LC_1RE1RF_0RG0RA_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_797_01 : ~halts (TM_from_str "1RB---_1LC1LC_0LA1LD_0RE1LF_0RC1RE_0LB0LG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RA1RD_0LE1RF_0LC1LE_0RB0RG_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_797_02 : ~halts (TM_from_str "1RB---_1LC1LC_0LD0RC_1RE1LG_0RF0LC_1LC0RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_797_03 : ~halts (TM_from_str "1RB---_1LC1LC_0LD1RC_0RE0RD_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_797_04 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_0RF1LC_1RD0LD_1LA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_797_05 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_0RG1RE_1LF1LG_0LA1LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RE0LD_0LG1LE_1RF1RG_0RA1RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_797_06 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_0RG1RE_1LF1LG_1LA1LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RE0LD_0LG1LE_1RF1RG_1RA1RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_07 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_1RE1RC_1LG0LF_1LB0RG_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RE0LD_1LE1LC_1RG0RF_1RB0LG_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_08 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_1RE1RC_1LG0LF_1LB1RB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RE0LD_1LE1LC_1RG0RF_1RB1LB_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_09 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_1RE1RC_1LG0LF_1LB1RB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RE0LD_1LE1LC_1RG0RF_1RB1LB_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_797_10 : ~halts (TM_from_str "1RB---_1LC1LC_0LE1LD_0LC0LC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_11 : ~halts (TM_from_str "1RB---_1LC1LC_0LE1LD_0LC0LC_1RE1RF_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_12 : ~halts (TM_from_str "1RB---_1LC1LC_0LE1LD_0LC0RC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_13 : ~halts (TM_from_str "1RB---_1LC1LC_0LE1LD_0LC0RC_1RE1RF_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_797_14 : ~halts (TM_from_str "1RB---_1LC1LC_0LE1LD_1RC0LC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
