(* SBC7_7458.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7458) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_00 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RD0LC_1LA0RB_0RF0RG_1RB0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_01 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RD0LC_1LA0RB_0RF0RG_1RB0LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_02 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RD0LC_1LA0RB_0RF0RG_1RB0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_03 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RD0LC_1LA0RB_0RF0RG_1RB1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7458_04 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RF0LD_1RA1LD_0RB0RG_1LC---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7458_05 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RD1LC_---0LE_1LA0RF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7458_06 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RG0LD_0LE---_1RF1LB_0RB0LA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LF_0LG0RD_0RE---_1LF1RB_0LB0RA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_07 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LE1RD_0RC1LB_0LA0RF_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LF_1RE1LD_0LC1RB_0RA0LF_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_08 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD0LC_1LA0RE_---1LF_0RB0RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7458_09 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD0LC_1LA0RE_---1LF_0RB0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7458_10 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD0LC_1LA0RE_---1RF_0RB0RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7458_11 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD0LC_1LA0RE_---1RF_0RB0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7458_12 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD0RB_1LA1LE_0LD1RA_0RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_13 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE---_1RA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7458_14 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE1LD_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
