(* SBC7_14276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14276_00 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14276_01 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14276_02 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14276_03 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RA0RE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14276_04 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LF_1LE1RB_0LB---_1RA0RG_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14276_05 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD---_0LE1LD_1RE1RF_0RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14276_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_0LA0LE_---1LF_1LG0LC_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LA_0RA0RE_---1RF_1RG0RC_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14276_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD1LE_1LG0LC_0LA0RE_0LC0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD1RE_1RG0RC_0RA0LE_0RC0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14276_08 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD1LE_1LG0LC_0LA0RE_0LC1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD1RE_1RG0RC_0RA0LE_0RC1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14276_09 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD1RF_---1RE_1RB1LA_0RG1LG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14276_10 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_1RE0LF_0LA1RG_---1LD_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14276_11 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_1RE1LE_0LA1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14276_12 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_1RE1LE_0LD1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14276_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LB---_0LE1LD_1RE1RA_0RG1RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14276_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LB---_0LE1LD_1RE1RF_1RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
