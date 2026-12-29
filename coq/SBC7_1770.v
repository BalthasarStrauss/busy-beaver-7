(* SBC7_1770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1770_00 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD---_1LE0RE_0RF0LA_1RG1LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RA_1RD---_1RE0LE_0LF0RA_1LG1RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1770_01 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD0LE_1LE0RE_0LF0RG_1RG1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1770_02 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD1LF_0RE0LB_0RF1RE_1LA0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RA_1RD1RF_0LE0RB_0LF1LE_1RA0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1770_03 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE---_0RF0RG_1LB1RC_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1770_04 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE---_0RF0RG_1RA1RC_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_05 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LF_0RF0RD_1RA1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_06 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LF_0RF0RD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_07 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LG_0RF0RD_1LB1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_08 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LG_0RF0RD_1LB1RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_09 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LG_0RF0RD_1LB1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_10 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LG_0RF0RD_1RA1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_11 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE0LG_0RF0RD_1RA1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_12 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE1LF_0RF0RD_1RA1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_13 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE1LG_0RF0RD_1LB1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1770_14 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD1LB_0RE1LG_0RF0RD_1RA1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
