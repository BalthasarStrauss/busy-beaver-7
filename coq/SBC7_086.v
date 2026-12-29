(* SBC7_086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 86) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_086_00 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LB_1RE1RA_0RF0RE_0LA0RD_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_086_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LB_1RE1RA_0RF0RE_0LA1RD_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_086_02 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_0RE1LA_1RF0LC_1LD1RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_0LE1RA_1LF0RC_1RD1LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_086_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD1RF_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_086_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RG0RE_1RF1RA_0RG0RD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_086_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RC_0RA0RF_0RG0RC_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LC_0LA0LF_0LG0LC_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_086_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RF_0RA0RF_1RE0RF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LF_0LA0LF_1LE0LF_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_086_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RE1LD_0LB0RF_0RF0RE_1LG1RE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE1RD_0RB0LF_0LF0LE_1RG1LE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_086_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_0LE0RD_0RC1LA_1LE1RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_0RE0LD_0LC1RA_1RE1LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_086_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1RE1LB_0LD0RC_0RA0RE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_1LE1RB_0RD0LC_0LA0LE_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_086_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_1LE0RE_0LC0RB_0RD0LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_1RE0LE_0RC0LB_0LD0RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_086_11 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1RC_1RF1RE_1LF0LE_0LB1LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1LC_1LF1LE_1RF0RE_0RB1RG_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_086_12 : ~halts (TM_from_str "1RB---_1LC0RA_0RD1RC_1LE0RA_1LF0LG_1LG1LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD1LC_1RE0LA_1RF0RG_1RG1RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_086_13 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1LC0LG_0RA1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1RC0RG_0LA1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_086_14 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1LC0LG_0RA1RD_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1RC0RG_0LA1LD_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
