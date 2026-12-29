(* SBC7_502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_502_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1LB1RF_0LF1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1RB1LF_0RF1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_502_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1LE0RC_1RC0LF_1LB0LA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1RE0LC_1LC0RF_1RB0RA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_502_02 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RD_0LB1RG_0LF0RD_1LD1LA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_502_03 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RD_0RE0RC_1RF0LF_1LG1RD_1LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;1;0;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_502_04 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RG_1LB0RC_1LF0LE_0LA0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LG_1RB0LC_1RF0RE_0RA0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_502_05 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RG_1LB1LE_0LF0LA_1LD0RE_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LG_1RB1RE_0RF0RA_1RD0LE_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_502_06 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RG_1LB1LE_0LF0LA_1LD1LD_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LG_1RB1RE_0RF0RA_1RD1RD_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_502_07 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LF_0LB1RG_0LF0RD_1LD0LA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_502_08 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LF_0LB1RG_0LF0RD_1LD1LA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_502_09 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LG_0RE0LF_1LF1LC_0LC0RC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_502_10 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LG_0RE0LF_1LF1RD_0LC0RC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1RG_0LE0RF_1RF1LD_0RC0LC_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_502_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_502_12 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_502_13 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_502_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
