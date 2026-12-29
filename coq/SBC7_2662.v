(* SBC7_2662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2662_00 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_0LE0LE_1RA1LC_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2662_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_0LE0RC_1RA1LC_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2662_02 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1RC0LE_1RA1LC_0RG0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2662_03 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1RC0LE_1RA1LC_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2662_04 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RG_1LB---_0LF0LA_1LG0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LG_1RB---_0RF0RA_1RG0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2662_05 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RG_1LB---_0LF0LA_1LG0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LG_1RB---_0RF0RA_1RG0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2662_06 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RG_1LB---_0LF0LA_1RA0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LG_1RB---_0RF0RA_1LA0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2662_07 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RG_1LB---_0LF0LA_1RA0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LG_1RB---_0RF0RA_1LA0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_2662_08 : ~halts (TM_from_str "1RB0LD_0RC1LE_0RD0LG_1LE1RA_0LF0RG_0LG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2662_09 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD---_1RA1LA_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2662_10 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD---_1RA1LA_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2662_11 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LE0RA_0LA1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RE0LA_0RA1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2662_12 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LE0RA_0LA1LF_1LB---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RE0LA_0RA1RF_1RB---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2662_13 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LE0RF_0LA1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RE0LF_0RA1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2662_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LE0RF_0LA1LF_1LB---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RE0LF_0RA1RF_1RB---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
