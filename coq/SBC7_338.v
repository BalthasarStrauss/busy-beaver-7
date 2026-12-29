(* SBC7_338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_0RA1LF_0LB0LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_0LA1RF_0RB0RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_0RA1LF_0LB1LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_0LA1RF_0RB1RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_1RA1LF_0LB0LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_1LA1RF_0RB0RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_1RA1LF_0LB0LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_1LA1RF_0RB0RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_1RA1LF_0LB1LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_1LA1RF_0RB1RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_338_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0LA_1RG0LF_0LB0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0RA_1LG0RF_0RB0LE_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0LA_1RG0LF_0LB0RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0RA_1LG0RF_0RB0LG_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_338_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0LA_1RG0LF_0LB1LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0RA_1LG0RF_0RB1RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_338_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0RE_1RG1LF_0LB0LG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0LE_1LG1RF_0RB0RG_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_338_09 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_338_10 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RA_0LE0RB_0LF1RF_1LG1RD_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_338_11 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE0RB_1LF0LD_0LG0LB_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_338_12 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE0RB_1LF0LD_0LG1RD_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_338_13 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0LG0LF_1LE0LA_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_338_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0LG0LF_1RE0LA_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
