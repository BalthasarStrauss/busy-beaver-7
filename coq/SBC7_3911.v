(* SBC7_3911.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3911) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_00 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1LG_1LE0RA_1LA0LE_1LE1RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1RG_1RE0LA_1RA0RE_1RE1LC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1LG_1LE0RA_1LA0LE_1LE1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1RG_1RE0LA_1RA0RE_1RE1LC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_02 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RC_1LE0RA_1LA0LE_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1LC_1RE0LA_1RA0RE_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_03 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RE_0RE0RA_0LF---_1LG1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1LE_0LE0LA_0RF---_1RG1LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RG_1LE0RA_1LA0LE_1LE1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1LG_1RE0LA_1RA0RE_1RE1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RG_1LE0RA_1LA0LE_1LE1RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1LG_1RE0LA_1RA0RE_1RE1LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3911_06 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD---_0LE1LA_1LA0LE_1LE0RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD---_0RE1RA_1RA0RE_1RE0LG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_3911_07 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD---_0LE1LA_1LA0LE_1LE0RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD---_0RE1RA_1RA0RE_1RE0LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3911_08 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD---_0LE1LA_1LA0LE_1LE1RG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD---_0RE1RA_1RA0RE_1RE1LG_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3911_09 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD0LA_0LE1LA_1LA0RG_1LE0RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD0RA_0RE1RA_1RA0LG_1RE0LC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3911_10 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LC0RD_0LA0LE_1LD---_1LG0RA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RC0LD_0RA0RE_1RD---_1RG0LA_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3911_11 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LC1RD_0RG1LE_0LD1RA_---1LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3911_12 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD---_1RD1LE_0LE0RA_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD---_1LD1RE_0RE0LA_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3911_13 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3911_14 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
