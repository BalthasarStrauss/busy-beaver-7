(* SBC7_3077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3077_00 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LA0LE_1RC0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3077_01 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LA0LE_1RC0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3077_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LC---_0LA1LB_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RA0LF_1RC---_0RA1RB_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3077_03 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LC---_1RD1LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RA0LF_1RC---_1LD1RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3077_04 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LC---_1RD1LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RA0LF_1RC---_1LD1RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3077_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LE0RA_0RG1LF_1LC---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RE0LA_0LG1RF_1RC---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3077_06 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LE0RG_1LC1LF_0RA---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RE0LG_1RC1RF_0LA---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3077_07 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LE0RG_1LC1RF_---1LA_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RE0LG_1RC1LF_---1RA_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3077_08 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RA_1LD1LE_0LF1RB_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0LA_1RD1RE_0RF1LB_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3077_09 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RF_0LE0RG_1LA1LE_1LD---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3077_10 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RF_1LA0LE_1LD1LD_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3077_11 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RF_1RE0RG_1LA0RF_0LD---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3077_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA0LG_1LF---_1RD0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA0RG_1RF---_1LD0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3077_13 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA0LG_1LF---_1RF0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA0RG_1RF---_1LF0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3077_14 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA0RC_1LF---_1RB0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA0LC_1RF---_1LB0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
