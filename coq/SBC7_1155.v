(* SBC7_1155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1155_00 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RA0LD_0LE1RF_1RC1LC_0RC1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1155_01 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RD0LB_1LA0RE_1RA0RF_0RG1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1LD0RB_1RA0LE_1LA0LF_0LG1RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_1155_02 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RD0LB_1LA0LD_1RF0RE_0RA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_0LD0RB_1RA0RD_1LF0LE_0LA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1155_03 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RG0LD_1RE0LA_1RB0RF_---1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1155_04 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0RD_0RF0LC_1RE1RF_1LE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1155_05 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0RD_1RF0LC_---1RC_1LG0RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1155_06 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0RD_1RF0LC_---1RC_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1155_07 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0RD_1RF0LC_1RC0RB_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1155_08 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0RD_1RG0LC_0RC1RF_---0RD_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1155_09 : ~halts (TM_from_str "1RB0LA_1LC1LF_0RA0LD_0LE0RE_1RC0LA_1RE0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_1155_10 : ~halts (TM_from_str "1RB0LA_1LC1LF_0RD0LB_1RC0LE_1LA---_1RG0RF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RF_0LD0RB_1LC0RE_1RA---_1LG0LF_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1155_11 : ~halts (TM_from_str "1RB0LA_1LC1LF_1LE0RD_1RF0LC_0RB0LA_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1155_12 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RD0LB_---0RE_1RA0RG_1LA0RE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RF_1LD0RB_---0LE_1LA0LG_1RA0LE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1155_13 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LD0LC_1RE0RA_0RB0RF_1RD1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1155_14 : ~halts (TM_from_str "1RB0LA_1LC1LG_1RD0LB_0LA0RE_1RF0LC_0RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
