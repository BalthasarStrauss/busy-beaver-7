(* SBC7_11097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11097_00 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD0LD_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11097_01 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD0LD_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_11097_02 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD0RE_1RE0LA_0RF---_0RG0RC_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11097_03 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD0RE_1RE0LA_0RF---_0RG1RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11097_04 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD1LG_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11097_05 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD1RC_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11097_06 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD1RG_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11097_07 : ~halts (TM_from_str "1RB1RC_1LB0LC_1LD0LE_1LE0RE_0LF0RG_1RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0RC_1RD0RE_1RE0LE_0RF0LG_1LG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_11097_08 : ~halts (TM_from_str "1RB1RC_1LB0LC_1RD0RF_1LD0LE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0RC_1LD0LF_1RD0RE_1RF1RE_1LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11097_09 : ~halts (TM_from_str "1RB1RC_1LB0RA_0LD0LA_1RE1LC_0RF0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11097_10 : ~halts (TM_from_str "1RB1RC_1LB0RA_0LD0LA_1RG0RE_0LF---_1LC1RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_11097_11 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RB_1LA0LE_1RF---_1LG0LD_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LB_1RA0RE_1LF---_1RG0RD_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_11097_12 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RB_1LA0LE_1RF---_1LG0LD_1RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LB_1RA0RE_1LF---_1RG0RD_1LG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_11097_13 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RB_1LA0LE_1RF---_1LG1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LB_1RA0RE_1LF---_1RG1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11097_14 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RB_1LA1LE_1LF---_1LG0LD_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LB_1RA1RE_1RF---_1RG0RD_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
