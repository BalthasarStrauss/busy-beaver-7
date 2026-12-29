(* SBC7_3771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3771_00 : ~halts (TM_from_str "1RB0LF_0LC---_0LF0LD_0RE1LC_1RA1RF_1RG1LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3771_01 : ~halts (TM_from_str "1RB0LF_0LC---_0LF0LD_0RE1RC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3771_02 : ~halts (TM_from_str "1RB0LF_0LC---_0LF0LD_0RE1RC_1RA1RF_1RG1LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3771_03 : ~halts (TM_from_str "1RB0LF_0LC---_0LF0RD_1RE0LG_1RF1RD_1LD0RA_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3771_04 : ~halts (TM_from_str "1RB0LF_0LC---_0LF1LD_1LE0LC_1RF1RE_0RG0LG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3771_05 : ~halts (TM_from_str "1RB0LF_0LC---_0LG0RD_1RE0LE_1LA1RF_0RC1LC_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3771_06 : ~halts (TM_from_str "1RB0LF_0LC---_0RC0RD_1RE0LG_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LC0LD_1LE0RG_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3771_07 : ~halts (TM_from_str "1RB0LF_0LC---_0RD0RB_0LE0RF_1RF0LA_0RG1LE_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3771_08 : ~halts (TM_from_str "1RB0LF_0LC---_0RD0RB_1RE0LG_1RF1RD_1LD0RA_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3771_09 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1LB_1RE1LG_0RG0LA_0LD0LC_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1RB_1LE1RG_0LG0RA_0RD0RC_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3771_10 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RF_0LA0RG_1RG1LE_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3771_11 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB0LC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3771_12 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB0LC_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3771_13 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB0LF_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3771_14 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB1LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
