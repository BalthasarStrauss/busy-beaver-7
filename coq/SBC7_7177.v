(* SBC7_7177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_00 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1LA---_1RG0LA_1RE0RG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1RE0LA_0LD0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_02 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1RE0LA_0LE0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_03 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1RE0LA_1LD0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1RE0LA_1LE0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_05 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1RE0LD_0LE0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RG_1RE---_1RF0LA_1LE0RC_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7177_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD---_1LE0RE_0LB0RC_0RA0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD---_1RE0LE_0RB0LC_0LA0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_7177_08 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RA_1LE1RC_1LB0LG_0LE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD0LA_1RE1LC_1RB0RG_0RE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_09 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_1LE---_1RF0RG_0RC0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_1LE---_1RF0RG_0RC0LA_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7177_11 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LD0RA_1LB1LE_1LG1RC_0LD0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RF_1RD0LA_1RB1RE_1RG1LC_0RD0LE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_12 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LG_1RE1RG_0LA---_0LA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_13 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RD_1RE1RG_0LA---_0LA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7177_14 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RE_0LC---_1RF0RG_1RG0LA_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
