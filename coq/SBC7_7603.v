(* SBC7_7603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_7603_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_0LF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_0RF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_7603_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_0LG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_0RG---_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_7603_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_0LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_0RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_7603_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_1LG0LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_1RG0RD_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_7603_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [0;1;0;1;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_7603_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1RF1RB_1LA1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1LF1LB_1RA1RG_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110000 d1=110100 d1a=1101 *)
Lemma sbc7_7603_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LG_1LE0LF_0RA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RG_1RE0RF_0LA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;0;0] [1;0;1;0;1;0] [1;1;0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_7603_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LG_1LE0LF_0RA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RG_1RE0RF_0LA0RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110100 d1=110101 d1a=- *)
Lemma sbc7_7603_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LG_1LG0LF_0RA0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RG_1RG0RF_0LA0RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;0;1] [1;0;1;0;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_7603_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LG_1RF1RB_1LA1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RG_1LF1LB_1RA1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_7603_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0RF_1LE1RB_0LG1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0LF_1RE1LB_0RG1RF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_7603_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1LF_1LE1RB_1RD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1RF_1RE1LB_1LD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [0;1;0;1;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_7603_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1RF_1LE1RB_0LG1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1LF_1RE1LB_0RG1RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [0;1;0;1;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7603_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1RG_0LA1LF_0RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1LG_0RA1RF_0LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7603_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1RG_0LA1RF_0LB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1LG_0RA1LF_0RB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
