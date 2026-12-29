(* SBC7_227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_227_00 : ~halts (TM_from_str "1RB---_0LC0LD_0LE0LD_0LE0RE_1RF1LG_0RG1RB_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0RE0RD_0RE0LE_1LF1RG_0LG1LB_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_227_01 : ~halts (TM_from_str "1RB---_0LC0LD_0LE0LD_0RB0RE_1RF1LG_0RG1RB_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0RE0RD_0LB0LE_1LF1RG_0LG1LB_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_227_02 : ~halts (TM_from_str "1RB---_0LC0LD_0RD1LB_1RE1LG_1RF0RE_1LB0RD_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_227_03 : ~halts (TM_from_str "1RB---_0LC0LD_0RE1LA_0LG1LE_1RF0LG_1LC1RD_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LE1RA_0RG1RE_1LF0RG_1RC1LD_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_227_04 : ~halts (TM_from_str "1RB---_0LC0LD_0RF0LD_0LE0RG_1RC1LF_1LD1LA_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF0RD_0RE0LG_1LC1RF_1RD1RA_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_227_05 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RB0LE_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LB0RE_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_227_06 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RB0LE_1RC1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LB0RE_1LC1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_227_07 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RF0LE_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LF0RE_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_227_08 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RF0LE_1RD1LB_1LG0RG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LF0RE_1LD1RB_1RG0LG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_227_09 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RF0LE_1RD1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LF0RE_1LD1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_227_10 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_1RC1LE_0LD0RC_1LE1RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_227_11 : ~halts (TM_from_str "1RB---_0LC0LD_1LA0RB_1RF0RE_1RD0LG_0LG0RE_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RA0LB_1LF0LE_1LD0RG_0RG0LE_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_227_12 : ~halts (TM_from_str "1RB---_0LC0LD_1LA1RD_1RE0RG_0LF0RG_1LB1LF_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RA1LD_1LE0LG_0RF0LG_1RB1RF_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_227_13 : ~halts (TM_from_str "1RB---_0LC0LD_1LD0RC_0LE0RE_1RF1LG_1RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RD0LC_0RE0LE_1LF1RG_1LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_227_14 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_1RA1LC_1RF1RE_0RG1RF_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
