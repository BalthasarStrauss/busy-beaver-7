(* SBC7_5891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5891_00 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5891_01 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5891_02 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5891_03 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1RE_1LA0RE_0RF0LG_1LD1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5891_04 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1LC_1RA0LF_1RD1RF_1RB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD1RC_1LA0RF_1LD1LF_1LB0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_5891_05 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1LC_1RA0LG_1RF1RG_---0LG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD1RC_1LA0RG_1LF1LG_---0RG_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5891_06 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1RE_1RB0LG_1RF---_0RD0RA_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5891_07 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD1LE_0RE1LA_0LF1RD_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD1RE_0LE1RA_0RF1LD_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5891_08 : ~halts (TM_from_str "1RB0RE_1LB0RC_0LG1LD_1RE0LF_0RA1RF_0LC0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5891_09 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LD0RD_1LA0RF_1LC0LE_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0LC_1RD0LD_1RA0LF_1RC0RE_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5891_10 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LD0RD_1LA0RG_0LG0LF_1LC---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0LC_1RD0LD_1RA0LG_0RG0RF_1RC---_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5891_11 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LD0RD_1LA1RE_0LG0LF_1LC0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0LC_1RD0LD_1RA1LE_0RG0RF_1RC0RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5891_12 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LD0RD_1LA1RE_0RC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0LC_1RD0LD_1RA1LE_0LC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_5891_13 : ~halts (TM_from_str "1RB0RE_1LB0RC_1RE0LD_1LC0LF_1RA1RD_1LG---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5891_14 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0LD_1LE0RF_1LF1LG_1RA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0RD_1RE0LF_1RF1RG_1LA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.
