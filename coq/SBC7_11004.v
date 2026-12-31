(* SBC7_11004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_00 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA0RE_0RB0LC_1RB1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_01 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA0RE_0RB0LC_1RB1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_02 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA0RE_0RB0LC_1RB1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_03 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA0RE_0RB0LC_1RB1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_04 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA0RE_0RB0LC_1RB1RD_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_05 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA0RE_1LG0LC_0RD1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11004_06 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RF_0LA1RE_0RB0LF_1RB1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11004_07 : ~halts (TM_from_str "1RB1RC_0RC0LG_1RD---_1LE0RE_1RA0LF_1LE0LG_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11004_08 : ~halts (TM_from_str "1RB1RC_0RC0LG_1RD---_1LE0RE_1RA0LF_1LE1LG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11004_09 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LE_1LE0RA_1LG1LF_0LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD0RE_1RE0LA_1RG1RF_0RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11004_10 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LE_1LE0RA_1LG1LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD0RE_1RE0LA_1RG1RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11004_11 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LE_1LE0RG_1LG1LF_0LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD0RE_1RE0LG_1RG1RF_0RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11004_12 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LE_1LE0RG_1LG1LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD0RE_1RE0LG_1RG1RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11004_13 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RE_1LE0LG_1RF1LC_1RA0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11004_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RE_1LE0LG_1RF1LC_1RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
