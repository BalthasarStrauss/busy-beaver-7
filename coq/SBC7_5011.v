(* SBC7_5011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5011_00 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RE1RD_0RC0LA_1LF1LD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LE1LD_0LC0RA_1RF1RD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5011_01 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RE1RD_0RC0LA_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LE1LD_0LC0RA_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5011_02 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5011_03 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LE0LD_1LA0LF_0RE1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_1RE0RD_1RA0RF_0LE1LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5011_04 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LF0RD_1LE0RE_1RC0LF_0LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_1RF0LD_1RE0LE_1LC0RF_0RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5011_05 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RA0LD_1LA1RG_0LF1RF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_1LA0RD_1RA1LG_0RF1LF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5011_06 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RF1LD_0RA0LB_0LC---_1RG0RD_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5011_07 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0LD_0LC---_0RB0LG_1RG0RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0RD_0RC---_0LB0RG_1LG0LA_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_5011_08 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0RD_1RA0LC_1LD0LG_1RD0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0LD_1LA0RC_1RD0RG_1LD0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_5011_09 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0RD_1RA0LC_1LD0LG_1RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0LD_1LA0RC_1RD0RG_1LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_5011_10 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0RD_1RA0LC_1LD1LG_1RF0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0LD_1LA0RC_1RD1RG_1LF0RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5011_11 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RC0LD_1RE0LA_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5011_12 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RG1RD_1RF0RE_1LD---_0RC0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5011_13 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RG1RD_1RF1RE_0LB---_0RC0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5011_14 : ~halts (TM_from_str "1RB0RB_1LC1LG_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RG_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
