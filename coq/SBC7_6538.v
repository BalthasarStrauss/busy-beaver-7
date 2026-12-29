(* SBC7_6538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6538_00 : ~halts (TM_from_str "1RB0RG_0LC1LF_---0RD_1LE1RA_0RB0LF_1LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_---0LD_1RE1LA_0LB0RF_1RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_6538_01 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LF0RD_0RE1LB_1LA1RA_1LD0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1RF0LD_0LE1RB_1RA1LA_1RD0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6538_02 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RD0LB_1RE0RA_0RF0RF_1LB1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6538_03 : ~halts (TM_from_str "1RB0RG_0LC1LG_---0RD_1LE1RA_1LF0LE_1RC0LD_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RG_---0LD_1RE1LA_1RF0RE_1LC0RD_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6538_04 : ~halts (TM_from_str "1RB0RG_0LC1LG_1RD1RC_1LE---_0LB1RF_0RA1RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6538_05 : ~halts (TM_from_str "1RB0RG_0LC1LG_1RD1RC_1LE---_1LF1RF_0RA1RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6538_06 : ~halts (TM_from_str "1RB0RG_0LC1RA_---1RD_1LE0RB_1RB1LF_1RD0LF_0LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6538_07 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0LD_0RE0LB_1LB1RF_1LB---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6538_08 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0LD_0RE0LF_1LB1RC_0RA1LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6538_09 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0LD_0RE1LB_1LF1RC_0RD---_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6538_10 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD1LB_0RE1LB_---0RF_1LC1LC_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6538_11 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE0LB_1LB1RE_0RE---_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_6538_12 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE1RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6538_13 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0RD_0LE---_1LB1RC_0RE1LA_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6538_14 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF1RD_0LE0LE_0LC1LE_0LB---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
