(* SBC7_10472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10472_00 : ~halts (TM_from_str "1RB1RA_0RC0RC_0RD1RB_1LD1LE_0LF0LG_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LC_0LD1LB_1RD1RE_0RF0RG_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10472_01 : ~halts (TM_from_str "1RB1RA_0RC0RC_0RD1RB_1LD1LE_0LF1LG_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LC_0LD1LB_1RD1RE_0RF1RG_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10472_02 : ~halts (TM_from_str "1RB1RA_0RC0RC_1LD0RA_1LE1LF_1RE1LD_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LC_1RD0LA_1RE1RF_1LE1RD_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10472_03 : ~halts (TM_from_str "1RB1RA_0RC0RC_1LD0RE_1LE0LG_1LG0LF_1LD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10472_04 : ~halts (TM_from_str "1RB1RA_0RC0RC_1LD0RE_1LE1RB_1LG0LF_1LD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_10472_05 : ~halts (TM_from_str "1RB1RA_0RC0RC_1LD0RE_1LE1RB_1RA0LF_0LG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_10472_06 : ~halts (TM_from_str "1RB1RA_0RC0RC_1RD1RE_1LC1LF_0RA0LD_1LE0LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10472_07 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD---_0RE0RE_1RF0LF_1LG0RA_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10472_08 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD---_0RE0RE_1RF0LF_1LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111011 d1=111111 d1a=11111 *)
Lemma sbc7_10472_09 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LA1RF_1RE---_0LF0LF_1RC0LG_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10472_10 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LB1RC_0RA0LE_0LF1LF_1LD0RG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10472_11 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LB1RC_0RA0LE_0LF1LG_1LD---_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10472_12 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LB1RC_0RA0LE_0LF1LG_1LD---_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10472_13 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LB1RC_0RA0LE_1LF1LG_0RG---_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_10472_14 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD0LB_1LE1RG_0LF0LC_1RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.
