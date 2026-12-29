(* SBC7_5499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5499_00 : ~halts (TM_from_str "1RB0RD_0LB0LC_1RD1LG_0RE---_0RF1RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5499_01 : ~halts (TM_from_str "1RB0RD_0LB0RC_0LD---_0LE0RF_1RF1LD_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5499_02 : ~halts (TM_from_str "1RB0RD_0LB0RC_0LD---_1LE1RG_1LF0LE_1RA0LD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_0RD---_1RE1LG_1RF0RE_1LA0RD_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5499_03 : ~halts (TM_from_str "1RB0RD_0LB0RC_1RD---_1LE0LG_1LF0LE_1RA0LD_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_1LD---_1RE0RG_1RF0RE_1LA0RD_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5499_04 : ~halts (TM_from_str "1RB0RD_0LB0RC_1RD0LE_1LE0RA_0LG0LF_0RE---_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_1LD0RE_1RE0LA_0RG0RF_0LE---_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_5499_05 : ~halts (TM_from_str "1RB0RD_0LB0RC_1RD0LE_1LE0RA_0LG0LF_1LC---_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_1LD0RE_1RE0LA_0RG0RF_1RC---_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5499_06 : ~halts (TM_from_str "1RB0RD_0LB0RC_1RD0LE_1LE0RA_0LG0LF_1LC---_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_1LD0RE_1RE0LA_0RG0RF_1RC---_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5499_07 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD0LC_0RE0LA_1LF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD0RC_0LE0RA_1RF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5499_08 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD0LF_0RE0LG_1RF0LC_1LD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD0RF_0LE0RG_1LF0RC_1RD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5499_09 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LE_1RA0LE_1LG1RF_---0RA_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RE_1LA0RE_1RG1LF_---0LA_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5499_10 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LE_1RA0LE_1LG1RF_---0RA_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RE_1LA0RE_1RG1LF_---0LA_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5499_11 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LG_1RE0LA_0RF0LD_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RG_1LE0RA_0LF0RD_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5499_12 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LG_1RE0LA_0RF0RB_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RG_1LE0RA_0LF0LB_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5499_13 : ~halts (TM_from_str "1RB0RD_0LB1LC_0RC1RA_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5499_14 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD0LG_1RE0LA_0LF0RE_0RD1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD0RG_1LE0RA_0RF0LE_0LD1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
