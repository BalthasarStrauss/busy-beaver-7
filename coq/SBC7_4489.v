(* SBC7_4489.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4489) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4489_00 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4489_01 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RA0LD_1RA1LF_0RA0RF_0LD1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4489_02 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RB1LD_1LA---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LB1RD_1RA---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4489_03 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE1LD_1LA---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE1RD_1RA---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4489_04 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF1RD_0RF1LE_---0LB_1LA0RG_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4489_05 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LC0LD_1RE1LF_0RF---_0LA1RA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RC0RD_1LE1RF_0LF---_0RA1LA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4489_06 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LC1LD_1RE1LF_---0RF_0LA1RA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RC1RD_1LE1RF_---0LF_0RA1LA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4489_07 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LD1LC_1RE0LB_1RF1RA_1LA1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RD1RC_1LE0RB_1LF1LA_1RA1RE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4489_08 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RF0LD_1RE0LA_1RB1RC_1RD0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4489_09 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LD1RD_0RF1LE_---0RC_1LG0LA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1RD1LD_0LF1RE_---0LC_1RG0RA_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4489_10 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LD1RD_0RF1LE_---0RC_1LG0LA_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1RD1LD_0LF1RE_---0LC_1RG0RA_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4489_11 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RB1RD_1LB0RE_1LA0RC_0LB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LB1LD_1RB0LE_1RA0LC_0RB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4489_12 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RB1RD_1LB0RE_1LC0RC_0LB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LB1LD_1RB0LE_1RC0LC_0RB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4489_13 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RE0RD_0RE0LD_1LA0RG_---0LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4489_14 : ~halts (TM_from_str "1RB0LG_1LC1LG_---0LD_0LE1LB_1RF0LA_0RG1RE_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
