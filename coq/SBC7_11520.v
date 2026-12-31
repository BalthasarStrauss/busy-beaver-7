(* SBC7_11520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11520_00 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11520_01 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0LF_0RA1LD_0RE---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0RF_0LA1RD_0LE---_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11520_02 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0RA_0RA0RF_0LA---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0LA_0LA0LF_0RA---_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11520_03 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0RA_0RA1RF_0LC---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0LA_0LA1LF_0RC---_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11520_04 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11520_05 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB1LE_0RA0LF_---0RC_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB1RE_0LA0RF_---0LC_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11520_06 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB1LE_0RA1LF_---0RA_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB1RE_0LA1RF_---0LA_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11520_07 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB1LE_0RA1LF_---0RD_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB1RE_0LA1RF_---0LD_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11520_08 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RG0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LG0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_11520_09 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1RE1LB_0RF---_0RG0LC_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_1LE1RB_0LF---_0LG0RC_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_11520_10 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1RE1LB_0RF---_1RG0LC_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_1LE1RB_0LF---_1LG0RC_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_11520_11 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1RE1LB_0RF---_1RG0LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_1LE1RB_0LF---_1LG0RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11520_12 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LG0RD_1LE1LB_0LF---_1LC1LA_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_0RG0LD_1RE1RB_0RF---_1RC1RA_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11520_13 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LG0RD_1LE1LB_0LF---_1LC1LA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_0RG0LD_1RE1RB_0RF---_1RC1RA_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11520_14 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RD1RC_0LE0RG_1LF0LC_1RD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
