(* SBC7_12488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_12488_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_---0LE_0LA0LF_1RA1LE_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12488_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_0LA0LE_1RA0LC_0RA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12488_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_0LA0LE_1RA0LC_0RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12488_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_0LA0LE_1RA0LC_0RA0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12488_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_0LA0LE_1RA0LC_0RA1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12488_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_0LA0LE_1RA0LC_0RA1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_12488_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_0LC0LE_0LA0LF_1RA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12488_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LF1LF_0RC---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RF1RF_0LC---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12488_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LF1LF_1LC---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RF1RF_1RC---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12488_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LG0LF_0RE---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RG0RF_0LE---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12488_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LG1LF_0RC---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RG1RF_0LC---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12488_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LG1LF_1LC---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RG1RF_1RC---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12488_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB1LE_1RF0RD_---0LC_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB1RE_1LF0LD_---0RC_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_12488_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12488_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_1RB1LE_1LF0LD_1LD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_1LB1RE_1RF0RD_1RD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
