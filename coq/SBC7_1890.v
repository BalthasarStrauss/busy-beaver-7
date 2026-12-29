(* SBC7_1890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_1890_00 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LA0LB_0RA0RA_---1LG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_1890_01 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LA0LB_1LC0RA_---1LG_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_1890_02 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LA0LB_1LC0RA_---1LG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1890_03 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LE0RA_1RB1RC_---0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1890_04 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LE0RA_1RB1RC_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1890_05 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LE0RA_1RB1RF_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1890_06 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RG_1RE0LF_1LA0RE_1LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LG_1LE0RF_1RA0LE_1RC0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1890_07 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD---_0LE0RA_1RB1RF_1LF1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD---_0RE0LA_1LB1LF_1RF1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1890_08 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD0LB_1LE1RG_0RB0LF_0LA1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_1890_09 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD0RG_0LD1LE_1LF---_0LA0LE_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD0LG_0RD1RE_1RF---_0RA0RE_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_1890_10 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD0RG_0LE---_0LA1LF_1LE0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD0LG_0RE---_0RA1RF_1RE0LF_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1890_11 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1LG_0RE---_0RF0RD_1LB1RC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1890_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1890_13 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1RD_1LE1RG_0RB0LF_0LA1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1890_14 : ~halts (TM_from_str "1RB0LC_0RC0LG_0LD0RF_1LE0RB_1RC1LF_0RA---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
