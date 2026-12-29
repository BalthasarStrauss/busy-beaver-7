(* SBC7_1996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1996_00 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1RG_0LE0RA_1LF0RE_1RD0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1996_01 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1RG_0LE0RA_1LF0RE_1RD0LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=111011 d1a=- *)
Lemma sbc7_1996_02 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0LE_0LE---_1RF0LF_1RG1LA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1996_03 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RE_1LA0LF_0RF0RE_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LE_1RA0RF_0LF0LE_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1996_04 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RE_1LA0LG_1RF0RE_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LE_1RA0RG_1LF0LE_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_1996_05 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1LB_1LE0RD_1RF0LE_1RG1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1RB_1RE0LD_1LF0RE_1LG1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=1101 *)
Lemma sbc7_1996_06 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1LC_1LB0LE_1RF0RE_1RB0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1RC_1RB0RE_1LF0LE_1LB0LG_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1996_07 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1LE_0RE0LB_0LF1RD_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1RE_0LE0RB_0RF1LD_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1996_08 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1LE_1LA0LG_0RF---_1RD0RF_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1RE_1RA0RG_0LF---_1LD0LF_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1996_09 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RC_1LE1RB_1LB1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1LC_1RE1LB_1RB1RF_0RE0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1996_10 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_0LE0RA_0RF1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1996_11 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1996_12 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1996_13 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_1LA0LD_0LE0RF_1RG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1LE_1RA0RD_0RE0LF_1LG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1996_14 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_1LA0LF_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1LE_1RA0RF_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.
