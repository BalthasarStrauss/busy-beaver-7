(* SBC7_372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_372_00 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LC_1LE0RC_0RC0LF_1LB0LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RC_1RE0LC_0LC0RF_1RB0RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_372_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LC_1LE0RC_1LF0LF_1LB0LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RC_1RE0LC_1RF0RF_1RB0RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_372_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LC_1LE0RC_1RC0LF_1LB0LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RC_1RE0LC_1LC0RF_1RB0RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_372_03 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LE_0RE0LG_1LF1LA_0LC0RB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RE_0LE0RG_1RF1RA_0RC0LB_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_372_04 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LF_0RE0LE_1LB1RC_0LC0RD_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_372_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LG_1LE0RB_1LB0LF_0LE1LA_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RG_1RE0LB_1RB0RF_0RE1RA_1LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_372_06 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE0LC_1RF0LB_1LB0RB_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_372_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE0LC_1RF1RF_1LB0RB_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_372_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE0LC_1RF1RF_1LB0RB_0LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_372_09 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE1RB_1RF0LB_1LB0RB_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_372_10 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE1RB_1RF1RF_1LB0RB_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_372_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE1RB_1RF1RF_1LB0RB_0LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_372_12 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RE_0LE0LE_1RA1LF_0LD0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_372_13 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RE_0LE0LE_1RA1LF_0LD1RD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_372_14 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RE_0LE0LE_1RA1LF_0LD1RF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
