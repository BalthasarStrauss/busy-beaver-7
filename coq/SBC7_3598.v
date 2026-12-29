(* SBC7_3598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3598_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1RD_---1LA_1LF0RG_1LA0LC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1LD_---1RA_1RF0LG_1RA0RC_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3598_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1RD_1LF0RB_1LD---_1LC0LF_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1LD_1RF0LB_1RD---_1RC0RF_1LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3598_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1RD_1LF0RB_1LD---_1LC0LF_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1LD_1RF0LB_1RD---_1RC0RF_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3598_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1RD_1RE0RD_0LF0LF_0RB1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3598_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LC_1RE1RB_0RF0RE_1RB---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3598_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1LC_1RE1RD_1RF0LB_---1RB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_3598_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF0LD_0RE1LB_1RC1RD_1RA0RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_3598_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF0LD_0RE1LB_1RC1RD_1RA1RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3598_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF0RD_1LA1RD_1RC---_1RE1LG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3598_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_0RA---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_0LA---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3598_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_0RG---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_0LG---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3598_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_1RE---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_1LE---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3598_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1RD_0RB0LA_0LF---_1RD1LB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1LD_0LB0RA_0RF---_1LD1RB_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3598_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1RD_0RB0LA_0LF---_1RD1LB_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1LD_0LB0RA_0RF---_1LD1RB_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3598_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1RD_0RB0LA_0LF---_1RD1LB_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1LD_0LB0RA_0RF---_1LD1RB_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
