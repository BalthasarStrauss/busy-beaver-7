(* SBC7_12280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_12280_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LE_1LE1LF_1RB0RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RE_1RE1RF_1LB0LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_12280_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LE_1LE1LF_1RB1RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RE_1RE1RF_1LB1LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011000 d1=011001 d1a=01 *)
Lemma sbc7_12280_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LF_0LE---_0LF0LD_1RG1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RF_0RE---_0RF0RD_1LG1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12280_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RC_1LE0RE_1RF0LC_1RB0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12280_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RC_1LE0RE_1RF0LC_1RB0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_12280_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_0LE0RB_1RA0LF_1LD0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_12280_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_0LE0RB_1RA0LF_1LD0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_12280_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_0LE0RD_1RA0LF_1LD0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_12280_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_0LE1LB_1RA0LF_1RC1LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_12280_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_12280_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_12280_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12280_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LB_0LE1RA_1RD0LF_1LE1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12280_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LC_0LE---_0LF1LE_1RF1RB_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12280_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LC_0LE0LB_0LF1LE_1RF1RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
