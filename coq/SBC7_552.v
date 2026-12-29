(* SBC7_552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_552_00 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1LB1LF_0RF0LD_1LE0LA_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1RB1RF_0LF0RD_1RE0RA_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_552_01 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1LB1LF_0RG0LD_1LE0LA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1RB1RF_0LG0RD_1RE0RA_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_552_02 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1RB0LE_1LF1LG_0LD1LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1LB0RE_1RF1RG_0RD1RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_552_03 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1RE0RG_1RA0RF_1LC1RB_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101100 d1=101110 d1a=10111 *)
Lemma sbc7_552_04 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1LD1LE_0LF0LG_1LA0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_1RD1RE_0RF0RG_1RA0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_552_05 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_0LE1LG_0LF0LF_1RA1LD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_552_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_0RB0RD_0LF0RG_1RA1LG_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_552_07 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_1LB0RA_0LD0LF_0LD1LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LF_1RB0LA_0RD0RF_0RD1RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=010101 d1a=- *)
Lemma sbc7_552_08 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LA_0RE1LF_1RF0LG_0LE0RB_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_552_09 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_552_10 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LD_1LC1LB_1LE0RF_1RG1RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_552_11 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RG_1LB1LF_1LD1LD_0LE0LA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LG_1RB1RF_1RD1RD_0RE0RA_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_552_12 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1LE_0LE1LG_0RB1LF_1LG0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD1RE_0RE1RG_0LB1RF_1RG0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_552_13 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RB_1LC1LF_1LF1RA_1RC0LG_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_552_14 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RC_1LE0RB_0LG0LF_1LG0LA_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
