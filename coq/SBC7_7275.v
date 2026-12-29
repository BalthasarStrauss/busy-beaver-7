(* SBC7_7275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7275_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RC_1LE0LA_1LA0LD_1LG0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD1LC_1RE0RA_1RA0RD_1RG0RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7275_01 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RC_1LE0LG_1LA0LD_1LE0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD1LC_1RE0RG_1RA0RD_1RE0RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7275_02 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RC_1LE0RE_1LA0LD_0LG0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD1LC_1RE0LE_1RA0RD_0RG0RA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7275_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RC_1LE0RE_1LA0LD_1LG0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD1LC_1RE0LE_1RA0RD_1RG0RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7275_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RC_1LE1LG_1LA0LD_1LE0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD1LC_1RE1RG_1RA0RD_1RE0RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7275_05 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1LB0RC_1LB0RG_0LG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7275_06 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1LB0RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_7275_07 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1LB1RC_1LB0RG_0LG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7275_08 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1RE0RC_1LB0RG_0LG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7275_09 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1RE0RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_7275_10 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1RE1RC_1LB0RG_0LG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7275_11 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LA_1RD1RE_1LB0RB_0LG1LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7275_12 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LA_1RD1RE_1LB0RB_1LG1LC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7275_13 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LA_1RD1RE_1LB0RG_---1LC_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7275_14 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0RA_0RD1LE_1LF---_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD0LA_0LD1RE_1RF---_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
