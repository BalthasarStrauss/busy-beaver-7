(* SBC7_811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_811_00 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0LD_0LB0RD_1RF1RE_1LC0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_811_01 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0LD_0LB1LC_1RF1RE_1LC0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_811_02 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0LD_0RC1LE_0LG0RF_1RB1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA0RD_0LC1RE_0RG0LF_1LB1LF_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_811_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0LD_0RC1RG_0LG0RF_1RB1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA0RD_0LC1LG_0RG0LF_1LB1LF_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_811_04 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1RD_0RB0RC_1LF1RE_1RD1LG_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA1LD_0LB0LC_1RF1LE_1LD1RG_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_811_05 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1RD_0RC0LE_1LG0LF_0RD1LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA1LD_0LC0RE_1RG0RF_0LD1RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_811_06 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1RD_0RC0RD_1RC0LF_1LD0LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA1LD_0LC0LD_1LC0RF_1RD0RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_811_07 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1RD_0RC1RD_0LG0LF_0RD1LE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA1LD_0LC1LD_0RG0RF_0LD1RE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_811_08 : ~halts (TM_from_str "1RB---_1LC1LE_1LB0RD_0RB1RD_0LF0LG_0LA0RF_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RB0LD_0LB1LD_0RF0RG_0RA0LF_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_811_09 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0RD_0LF0RE_0RC0LG_1RE1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD0LD_0RF0LE_0LC0RG_1LE1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_811_10 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0RD_0LF1LA_0LG0RC_1RG1LE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD0LD_0RF1RA_0RG0LC_1LG1RE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_811_11 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0LF1RE_0LG0RC_1LA1LE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0RF1LE_0RG0LC_1RA1RE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_811_12 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RD_1RF0LB_1LD0LF_1LD0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LD_1LF0RB_1RD0RF_1RD0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_811_13 : ~halts (TM_from_str "1RB---_1LC1LE_1LF0RD_0RG1RE_1LF0RF_1RG0LG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_811_14 : ~halts (TM_from_str "1RB---_1LC1LE_1RB0LD_0LB0LF_1LF0RE_1RG1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1LB0RD_0RB0RF_1RF0LE_1LG1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.
