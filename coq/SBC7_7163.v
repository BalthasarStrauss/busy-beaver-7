(* SBC7_7163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG0RD_0LA0RB_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG0LD_0RA0LB_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7163_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG0RD_0LA0RB_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG0LD_0RA0LB_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG1LC_0LA0RB_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG1RC_0RA0LB_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_03 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG1LC_0LA0RB_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG1RC_0RA0LB_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG1LC_0LA0RB_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG1RC_0RA0LB_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_05 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG1LC_0LA0RB_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG1RC_0RA0LB_0LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LG_1RF0LE_1LC0RD_0LA0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0RG_1LF0RE_1RC0LD_0RA0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7163_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0RG_1RF0LE_1LC0RD_0LA0RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0LG_1LF0RE_1RC0LD_0RA0LB_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=01 *)
Lemma sbc7_7163_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LA_1RE0LC_0RG0RF_0RG---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7163_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LC_1RG0LE_1LC1LF_0RB---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RC_1LG0RE_1RC1RF_0LB---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7163_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LG_1RF0LE_1LC0RD_0LA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RG_1LF0RE_1RC0LD_0RA0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7163_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0LF_0LE0LG_1RA0LF_0RB1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7163_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD1RD_0LE0LG_1RA0LF_0RB1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7163_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LC1LD_0LG0RA_0RF---_1RD0LD_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010101 d1=001101 d1a=- *)
Lemma sbc7_7163_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD---_1LA1LE_1RF0LC_0RG0RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
