(* SBC7_4458.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4458) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4458_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LA0RD_0RF0RF_1RB0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1RA0LD_0LF0LF_1LB0RA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4458_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LA0RD_0RF0RF_1RB0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1RA0LD_0LF0LF_1LB0RF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4458_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LA1LA_1LB0RF_0RD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1RA1RA_1RB0LF_0LD1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_4458_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LA1LE_0RA0RF_0RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1RA1RE_0LA0LF_0LD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4458_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1RB1LG_1RF1RA_---0RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1LB1RG_1LF1LA_---0LA_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4458_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_0LE0LF_1RA1LA_1LD0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_0RE0RF_1LA1RA_1RD0RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4458_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_0LE0LF_1RA1LA_1LD0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_0RE0RF_1LA1RA_1RD0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4458_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_0LE0LF_1RA1LA_1LG0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_0RE0RF_1LA1RA_1RG0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4458_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_1LA0LF_1RA1LA_1LD0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_1RA0RF_1LA1RA_1RD0RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4458_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_1LA0LF_1RA1LA_1LD0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_1RA0RF_1LA1RA_1RD0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4458_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_1LA0LF_1RA1LA_1LG0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_1RA0RF_1LA1RA_1RG0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4458_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4458_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4458_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4458_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
