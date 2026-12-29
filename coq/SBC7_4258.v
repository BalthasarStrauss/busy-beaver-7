(* SBC7_4258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4258_00 : ~halts (TM_from_str "1RB0LG_0LB0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_4258_01 : ~halts (TM_from_str "1RB0LG_0LB0RC_0LD0RG_0RE0RA_1LF---_1LA0LE_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_0RD0LG_0LE0LA_1RF---_1RA0RE_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4258_02 : ~halts (TM_from_str "1RB0LG_0LB0RC_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4258_03 : ~halts (TM_from_str "1RB0LG_0LB0RC_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4258_04 : ~halts (TM_from_str "1RB0LG_0LB0RC_0RD0LE_1LE1RF_0LF0RA_1RC1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4258_05 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4258_06 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4258_07 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4258_08 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RD_0LE1RF_1RF1LC_0RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4258_09 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1RF_1LE0LC_1LA0LF_0RE1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1LF_1RE0RC_1RA0RF_0LE1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4258_10 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD---_1LE1RB_0RC0LF_1LA1LC_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD---_1RE1LB_0LC0RF_1RA1RC_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4258_11 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD---_1LE1RB_1RB0LF_1LA1LC_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD---_1RE1LB_1LB0RF_1RA1RC_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4258_12 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD---_1LE1RB_1RC0LF_1LA1LC_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD---_1RE1LB_1LC0RF_1RA1RC_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4258_13 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD---_1RE1RF_1LF0RA_1RD0LG_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_4258_14 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD0LD_1LE0LG_0RA1LF_1LC---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD0RD_1RE0RG_0LA1RF_1RC---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.
