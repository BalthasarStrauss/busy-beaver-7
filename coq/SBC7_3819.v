(* SBC7_3819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_3819_00 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RD1LB_0LD0RE_1RB---_1LG1RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LD1RB_0RD0LE_1LB---_1RG1LD_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3819_01 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE0RD_1RC1RA_0LF---_1LG1LF_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LE0LD_1LC1LA_0RF---_1RG1RF_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3819_02 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE0RD_1RC1RA_1LD---_1LG1LF_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LE0LD_1LC1LA_1RD---_1RG1RF_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3819_03 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE1LD_0LE0LC_0RA---_1LG0RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LE1RD_0RE0RC_0LA---_1RG0LD_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_04 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE1LD_1LB1RE_0RD1LA_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LE1RD_1RB1LE_0LD1RA_0LE0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3819_05 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE1RD_0RC---_1LA0LG_1LE0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LE1LD_0LC---_1RA0RG_1RE0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3819_06 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE1RD_0RC---_1LA0LG_1LE0RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LE1LD_0LC---_1RA0RG_1RE0LA_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_07 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RF0LD_0RE0LD_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3819_08 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RF0RD_0LE---_1LA0LG_1LE0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1LF0LD_0RE---_1RA0RG_1RE0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3819_09 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RF1RD_0LE---_0LA0RB_0RG1LE_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_10 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1RD_1RE0LF_1LC0RA_1LD1RF_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_12 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LD1RD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_13 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LE0RD_0RB---_1RF1RB_1LA0RC_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3819_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LE0RD_0RB---_1RF1RB_1LA0RC_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
