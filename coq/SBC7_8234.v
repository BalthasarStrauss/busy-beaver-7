(* SBC7_8234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8234_00 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD1RE_0LA1LB_0RF0LA_0LA0RB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8234_01 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD1RE_0RE1RE_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_8234_02 : ~halts (TM_from_str "1RB1LD_1LB0RC_0RD1LA_1RE0LE_0LF0RA_1RG1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8234_03 : ~halts (TM_from_str "1RB1LD_1LB0RC_0RF1LD_0LE---_1RF0LA_0RG0LB_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8234_04 : ~halts (TM_from_str "1RB1LD_1LB0RC_0RF1LD_0LE---_1RF0LA_0RG0LB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8234_05 : ~halts (TM_from_str "1RB1LD_1LB0RC_0RG0LD_1LE0RC_1RF0LA_1RD1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_06 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0LE_0LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0RE_0RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_07 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0LE_0LF0RA_1LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0RE_0RF0LA_1RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8234_08 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0LE_0LF0RA_1LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0RE_0RF0LA_1RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_09 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0LE_0LF0RA_1LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0RE_0RF0LA_1RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8234_10 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0LE_0LF0RG_1LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0RE_0RF0LG_1RA1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_11 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RA_0LF0RA_1LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LA_0RF0LA_1RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_12 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RC_0LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LC_0RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_13 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RC_0LF0RA_1LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LC_0RF0LA_1RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8234_14 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RG_0LF0RA_1LA0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LG_0RF0LA_1RA0RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
