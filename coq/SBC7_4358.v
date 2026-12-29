(* SBC7_4358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4358_00 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD0RB_1LE1RA_---0LF_0LA1LD_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4358_01 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD1LC_1LE0RE_0RC0LF_1LA---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD1RC_1RE0LE_0LC0RF_1RA---_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4358_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LG_1LE1RA_0LF1LC_0LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4358_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD1LD_1LE1RB_1LF1LA_1LC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD1RD_1RE1LB_1RF1RA_1RC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4358_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LE_1LE0LB_1RF0LC_1RG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RE_1RE0RB_1LF0RC_1LG0LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4358_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RC_1LE0LG_0LD0LF_1RB---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LC_1RE0RG_0RD0RF_1LB---_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4358_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RC_1LE1LG_0LD0LF_1RB---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LC_1RE1RG_0RD0RF_1LB---_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4358_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_0LE---_1RA0LF_1LB1LE_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4358_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_0LE---_1RA1RF_0LA0RB_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4358_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_0LE0RB_1RA1RF_0LA---_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4358_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_0LE0RB_1RA1RF_0LA---_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4358_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_1RE1LG_---0RF_1RG1RA_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4358_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE---_0RG0LF_1RA1LE_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4358_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE---_0RG0LF_1RA1LE_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_4358_14 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE1RE_1RA0LF_0RD1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.
