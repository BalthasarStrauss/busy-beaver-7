(* SBC7_8099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8099_00 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD1RE_0LA0RG_1RF1RB_0LB0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8099_01 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD1RE_0LA0RG_1RF1RD_0LB0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_8099_02 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0LD_1LE0RG_1LA0LF_0RB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD0RD_1RE0LG_1RA0RF_0LB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_8099_03 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0LF_1LE0RG_1LA1LF_0LA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD0RF_1RE0LG_1RA1RF_0RA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0011 d1a=11 *)
Lemma sbc7_8099_04 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0LF_1LE0RG_1LA1LF_0LA---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD0RF_1RE0LG_1RA1RF_0RA---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_8099_05 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0LF_1LE0RG_1LA1LF_0LA---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD0RF_1RE0LG_1RA1RF_0RA---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_8099_06 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0LG_1RE0RF_1LA1LG_---1RB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD0RG_1LE0LF_1RA1RG_---1LB_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8099_07 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0RG_1LE1LB_0LF1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD0LG_1RE1RB_0RF1RF_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8099_08 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD---_1LA0LB_1RB1RF_0LD0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8099_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0LE_1RE0LF_1LD0RG_1LB0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8099_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0LE_1RE0LF_1LD0RG_1LB1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8099_11 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RF_1LA0LB_1RB1RC_1RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8099_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RF_1LA0LG_1RB1RC_1RE0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_8099_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RG_1RE0LB_1LF1RG_---1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8099_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD1LE_0LA1RF_0RD1LD_0RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
