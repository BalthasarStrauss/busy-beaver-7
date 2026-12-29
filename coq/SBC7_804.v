(* SBC7_804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_804_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RB0LD_1LE1RF_1RF0LF_0LC0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LB0RD_1RE1LF_1LF0RF_0RC0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_804_01 : ~halts (TM_from_str "1RB---_1LC1LD_0RB0RD_0RE1RC_1LF0LE_1RG0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_804_02 : ~halts (TM_from_str "1RB---_1LC1LD_0RE0RD_1LG1RC_1LF1LA_0RE0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LE0LD_1RG1LC_1RF1RA_0LE0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_804_03 : ~halts (TM_from_str "1RB---_1LC1LD_0RE0RD_1LG1RC_1LF1LA_1RC0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LE0LD_1RG1LC_1RF1RA_1LC0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_04 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_0LE0RD_1RC1LG_1LD0RD_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_0RE0LD_1LC1RG_1RD0LD_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_05 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_0LE1LC_1RC1LG_1LD0RD_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_0RE1RC_1LC1RG_1RD0LD_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_06 : ~halts (TM_from_str "1RB---_1LC1LD_0RF1LD_0LE0RC_1RC0LC_1LA1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_804_07 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_1LG0RE_1RF1RE_1LC0RC_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_08 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_0LE1LE_0RF0LG_1LG1RE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_0RE1RE_0LF0RG_1RG1LE_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_09 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_0LE1RE_0RF0LG_1LG1RE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_0RE1LE_0LF0RG_1RG1LE_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_10 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_1LF1RE_0RD0LF_0LB1RG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_1RF1LE_0LD0RF_0RB1LG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_11 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_1LF1RE_0RD0LG_0LB0RE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_1RF1LE_0LD0RG_0RB0LE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_12 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_1LF1RE_0RD1LC_0LB0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_1RF1LE_0LD1RC_0RB0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_804_13 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_1LF1RE_0RD1LC_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_1RF1LE_0LD1RC_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_804_14 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_1LF1RE_0RD1LC_0LB1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_1RF1LE_0LD1RC_0RB1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
