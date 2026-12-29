(* SBC7_4273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4273_00 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0LG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0RG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4273_01 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LD_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4273_02 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD1LF_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD1RF_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4273_03 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD1RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD1LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4273_04 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4273_05 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1RG_0LB---_1LG0RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1LG_0RB---_1RG0LD_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4273_06 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RE1LD_1RC0LB_0RF1LG_1RA0RE_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4273_07 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA1RD_0RE---_1RF0RA_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA1LD_0LE---_1LF0LA_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4273_08 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA1RD_1RE1LG_1LB1LC_---1RG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA1LD_1LE1RG_1RB1RC_---1LG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4273_09 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RC_1RE---_1LF0RA_1RG1LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0LD1LC_1LE---_1RF0LA_1LG1RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4273_10 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4273_11 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RG1RD_0RE---_1LF1RA_0LA0RC_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_4273_12 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4273_13 : ~halts (TM_from_str "1RB0LG_0LC0LG_---0RD_1LE0LA_0LF0RB_1RA1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_---0LD_1RE0RA_0RF0LB_1LA1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4273_14 : ~halts (TM_from_str "1RB0LG_0LC0LG_---0RD_1LE1LA_0LF0RB_1RA1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_---0LD_1RE1RA_0RF0LB_1LA1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
