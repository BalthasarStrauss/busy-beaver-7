(* SBC7_1111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_1111_00 : ~halts (TM_from_str "1RB0LA_0LC1LF_1RD1LB_0RE0RG_1LB1RC_0RF0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_1111_01 : ~halts (TM_from_str "1RB0LA_0LC1LF_1RG1LD_1RE1LB_1RC1RF_0RE0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1111_02 : ~halts (TM_from_str "1RB0LA_0LC1LG_0LD1LC_1RD1RE_0RA0RF_1RE0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1111_03 : ~halts (TM_from_str "1RB0LA_0LC1LG_0LD1LC_1RE1RF_1RD---_0RA0RG_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1111_04 : ~halts (TM_from_str "1RB0LA_0LC1LG_1RE1LD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1111_05 : ~halts (TM_from_str "1RB0LA_0LC1LG_1RE1LD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_1111_06 : ~halts (TM_from_str "1RB0LA_0LC1LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1111_07 : ~halts (TM_from_str "1RB0LA_0LC1RB_---1LD_0LE1LF_1RE0LB_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_---1RD_0RE1RF_1LE0RB_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1111_08 : ~halts (TM_from_str "1RB0LA_0LC1RB_---1LD_0LE1LF_1RE0LC_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_---1RD_0RE1RF_1LE0RC_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1111_09 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE0LD_0RB0RC_1LF---_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE0RD_0LB0LC_1RF---_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1111_10 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE0LD_0RB0RD_1LF---_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE0RD_0LB0LD_1RF---_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1111_11 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE0LD_1LC1RF_1LA0RD_0LE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE0RD_1RC1LF_1RA0LD_0RE0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1111_12 : ~halts (TM_from_str "1RB0LA_0LC1RB_1RA0LD_1LE1RG_1LF---_1LA0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1LA0RD_1RE1LG_1RF---_1RA0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1111_13 : ~halts (TM_from_str "1RB0LA_0LC1RB_1RE1LD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1111_14 : ~halts (TM_from_str "1RB0LA_0LC1RB_1RE1LD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
