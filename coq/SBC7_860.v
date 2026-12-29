(* SBC7_860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_860_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB1RC_1RD0LD_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_860_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RC1LC_1RA0LD_1RG0LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_860_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RD1LC_1RA0LD_1RG0LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_860_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0RA_1LF1LC_0RG0RC_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_860_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0RF_0RA0LD_1RG0LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_860_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0RF_0RA0LD_1RG1RC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_860_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0RF_0RA0LD_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_860_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0RF_1RF0LD_1RG0LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_860_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0RF_1RF0LD_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_860_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1RC1RG_1LF1LC_0RG0RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_860_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1RE1LC_1LD0RA_1LG0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_1LE1RC_1RD0LA_1RG0LD_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_860_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1RE1LC_1LD0RA_1RG0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_1LE1RC_1RD0LA_1LG0LD_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_860_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0LA0RC_1RF1LG_0RB0LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_0RA0LC_1LF1RG_0LB0RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_860_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0LC0LD_1LF1LB_0RB1LG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_0RC0RD_1RF1RB_0LB1RG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_860_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0LE0RE_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_0RE0LE_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
