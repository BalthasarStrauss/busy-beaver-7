(* SBC7_3990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3990_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE0RD_0RA1LG_1RD---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE0LD_0LA1RG_1LD---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3990_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE0RD_1RD0RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE0LD_1LD0LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3990_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE0RE_0RA0RE_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE0LE_0LA0LE_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RF0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LF0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RG_0RB---_1LC0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LG_0LB---_1RC0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3990_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RG_0RF---_1LC0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LG_0LF---_1RC0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3990_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LE1RG_1LA---_1LC1LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1RE1LG_1RA---_1RC1RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0000 d1a=1 *)
Lemma sbc7_3990_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1RE---_1RG0RA_0LC0RA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1LE---_1LG0LA_0RC0LA_1LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;0;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3990_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1RE0RD_1LC0RD_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1LE0LD_1RC0LD_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3990_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1RE0RD_1LC0RD_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1LE0LD_1RC0LD_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3990_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LD_0RE0RA_0LB0RA_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RD_0LE0LA_0RB0LA_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
