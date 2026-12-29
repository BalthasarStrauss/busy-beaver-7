(* SBC7_5909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5909_00 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LF1RD_0RC1LA_0LB0RD_0LG---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RF1LD_0LC1RA_0RB0LD_0RG---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5909_01 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LF1RD_0RC1LA_0LB0RD_0LG---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RF1LD_0LC1RA_0RB0LD_0RG---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_5909_02 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD0LB_1RG1RE_1RB---_0LA0RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5909_03 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD0LD_1LB0RA_1RB0LG_0LE0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LD0RD_1RB0LA_1LB0RG_0RE0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5909_04 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD0LD_1LB0RA_1RB1LG_0LE0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LD0RD_1RB0LA_1LB1RG_0RE0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0000 d1a=1 *)
Lemma sbc7_5909_05 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RF1LD_1RA1LA_1RG1RA_1LD0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LF1RD_1LA1RA_1LG1LA_1RD0RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;0;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5909_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_---0LD_1LE0RB_1RF0LF_1LD0RA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_---0RD_1RE0LB_1LF0RF_1RD0LA_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5909_07 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LA1RD_0RC1LA_---1RF_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RA1LD_0LC1RA_---1LF_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5909_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD0LC_1RE1LC_0RF---_1RC1RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5909_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD0LD_1LE1LB_1RF---_0RB0LA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD0RD_1RE1RB_1LF---_0LB0RA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5909_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE1RD_0LD0LC_1RF1LB_0RB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE1LD_0RD0RC_1LF1RB_0LB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5909_11 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE1RD_0LE0LD_1RF1LB_0RB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE1LD_0RE0RD_1LF1RB_0LB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5909_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RF0LD_0LE1RB_1RC0LA_1RG---_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0LF0RD_0RE1LB_1LC0RA_1LG---_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5909_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RF0LD_0LE1RB_1RC0LA_1RG---_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0LF0RD_0RE1LB_1LC0RA_1LG---_0RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5909_14 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RF0LD_0LE1RB_1RC0LA_1RG---_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0LF0RD_0RE1LB_1LC0RA_1LG---_1RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
