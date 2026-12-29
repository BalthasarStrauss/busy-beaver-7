(* SBC7_5892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5892_00 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0LD_1LE1LG_1LF0RF_1RA0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0RD_1RE1RG_1RF0LF_1LA0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5892_01 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0LG_1LE---_1LF0RF_1RA0LC_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0RG_1RE---_1RF0LF_1LA0RC_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5892_02 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0LG_1LE---_1LF0RF_1RA0LC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0RG_1RE---_1RF0LF_1LA0RC_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5892_03 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD1LE_1RE1LF_0RA1RD_0LC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_5892_04 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LA1LD_1RA0LC_1LB0RF_1RA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RA1RD_1LA0RC_1RB0LF_1LA1LG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5892_05 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD0LE_0RC---_1LF0RG_1LG0RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD0RE_0LC---_1RF0LG_1RG0LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5892_06 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD0LE_0RC---_1LF0RG_1LG1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD0RE_0LC---_1RF0LG_1RG1LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_5892_07 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD0LF_1RA0LG_0RD0LE_0RB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD0RF_1LA0RG_0LD0RE_0LB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_5892_08 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD0LF_1RA0LG_0RD1RA_0RB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD0RF_1LA0RG_0LD1LA_0LB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_5892_09 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LB_1RA0LF_0RD0LE_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RB_1LA0RF_0LD0RE_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_5892_10 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LB_1RA0LF_0RD1RA_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RB_1LA0RF_0LD1LA_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5892_11 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LC_1RA0LF_0RD0LE_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RC_1LA0RF_0LD0RE_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5892_12 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LC_1RA0LF_0RD1RA_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RC_1LA0RF_0LD1LA_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_5892_13 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LF_1RA0LG_0RD0LE_1LB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RF_1LA0RG_0LD0RE_1RB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_5892_14 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LF_1RA0LG_0RD1RA_1LB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RF_1LA0RG_0LD1LA_1RB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.
