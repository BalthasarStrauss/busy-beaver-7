(* SBC7_7852.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7852) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_7852_00 : ~halts (TM_from_str "1RB1LD_0LB0RC_0RD1LC_1LE0RG_0LF---_1LA0LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_0LD1RC_1RE0LG_0RF---_1RA0RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7852_01 : ~halts (TM_from_str "1RB1LD_0LB0RC_0RD1RA_1LE0RG_0LF---_1LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_0LD1LA_1RE0LG_0RF---_1RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_7852_02 : ~halts (TM_from_str "1RB1LD_0LB0RC_0RD1RA_1LE0RG_0LF---_1LA0LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_0LD1LA_1RE0LG_0RF---_1RA0RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7852_03 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD0RF_0LE---_1RF0LA_0RG1LB_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7852_04 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD0RF_0LE---_1RF0LA_0RG1LB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7852_05 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RE_0LE0RF_1RF0LA_0RC1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7852_06 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7852_07 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7852_08 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD---_0LA0RE_1LF1RB_1LG0LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD---_0RA0LE_1RF1LB_1RG0RF_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7852_09 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD---_1RE0LF_1LA0RG_0LD0LA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7852_10 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD---_1RE0LF_1LA0RG_0LD1RD_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7852_11 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD---_1RE0LF_1LA0RG_0LD1RG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7852_12 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD0LE_0LA0RE_1LF0LG_1LC0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD0RE_0RA0LE_1RF0RG_1RC0RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_7852_13 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD0LE_0LA0RE_1LF1RB_1LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD0RE_0RA0LE_1RF1LB_1RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7852_14 : ~halts (TM_from_str "1RB1LD_0LB1LC_0RA0LG_1LE0RF_1RD0LA_1RD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1RC_0LA0RG_1RE0LF_1LD0RA_1LD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
