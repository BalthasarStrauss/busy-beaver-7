(* SBC7_10442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_00 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10442_01 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD---_0RE1LA_1RF0LD_1LD1RD_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1LD---_0LE1RA_1LF0RD_1RD1LD_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10442_02 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0LD_0RE1RF_1LF1RA_0LC---_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10442_03 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0LG_0LB1RE_0RF0LA_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0RD0RG_0RB1LE_0LF0RA_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10442_04 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RE_1LB0LC_0RF---_1LC1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0RD0LE_1RB0RC_0LF---_1RC1LA_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10442_05 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD1RC_1LA0RE_1RF0LD_0RC0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0RD1LC_1RA0LE_1LF0RD_0LC0RE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_06 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_07 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD---_1LE1RG_0LB0RC_1RA1RG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10442_08 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LD_1RE1RG_0LB---_0LB0RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_09 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0RA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0LA0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_10 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_11 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC1RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC1LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_12 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC1RA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC1LA_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_13 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10442_14 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1RE1RG_1LF---_0LB0RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
