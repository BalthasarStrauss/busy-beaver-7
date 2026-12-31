(* SBC7_11423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_11423_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0LF_0RC0LE_0RB1RC_1RE1LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_11423_01 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0LG_0RC0LE_0RB1LF_1LC---_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11423_02 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RA_1RB0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD0LA_1LB0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11423_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RA_1RC0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD0LA_1LC0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_11423_04 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RF_0RG0LE_0LA0LF_1RA1LE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=111111 d1a=1111 *)
Lemma sbc7_11423_05 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RF_1RA0LE_1RD1LC_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=111111 d1a=1111 *)
Lemma sbc7_11423_06 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RF_1RA0LE_1RD1LC_1RG0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11423_07 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RG_1LE0RE_0LF0LD_0LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11423_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RG_1LE0RE_0LF0LD_0LG---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11423_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD0LF_1RE0LB_0LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11423_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1RD_0RE0RB_1RF0LF_1LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11423_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1RD_1RE0RB_0LF0RG_0LA1LF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11423_12 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1RD_1RE0RB_1RF0LG_1LE---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11423_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0LA_0RE---_1LF1RA_1LG0LF_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11423_14 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0LA_0RE0LF_1LF1RA_1LG---_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
