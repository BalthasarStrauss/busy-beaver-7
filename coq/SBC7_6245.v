(* SBC7_6245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6245_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RF1RD_1LE0LC_---0LB_1RG0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6245_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RG0LD_1RE1LG_1LA---_1RD1RC_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6245_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RG1LA_---0LE_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LG1RA_---0RE_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6245_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RG1RB_0LA1LE_0LF0LB_0RC---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6245_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RG1RB_1LA1LE_0LF0LB_0RC---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6245_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_---0LD_1LE1LG_0LF1RG_1RG0LD_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_---0RD_1RE1RG_0RF1LG_1LG0RD_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6245_06 : ~halts (TM_from_str "1RB0RF_1LC0LE_---0LD_1RD1RA_0LD1LE_1RG0RD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6245_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LE0LD_0LE---_0LF1LB_1RF1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6245_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF0LD_0RA---_0RF0LC_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0RF0RD_0LA---_0LF0RC_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6245_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF0RD_---1LA_0RF0LC_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0RF0LD_---1RA_0LF0RC_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6245_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF1RD_---0LE_0RF0LC_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0RF1LD_---0RE_0LF0RC_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6245_11 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LF_1RA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RF_1LA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6245_12 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1RA0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1LA0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6245_13 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1RA0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1LA0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6245_14 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LG1LD_0RB---_1LA1RF_0RG0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RG1RD_0LB---_1RA1LF_0LG0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
