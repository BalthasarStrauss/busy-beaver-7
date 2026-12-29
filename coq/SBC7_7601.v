(* SBC7_7601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7601_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RA_1LA0LG_1RF0RE_1RC1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7601_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RA_1LA0LG_1RF0RE_1RD1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7601_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RA_1LA0LG_1RF0RE_1RD1RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7601_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1LA---_0RF0LG_0RG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7601_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1LA---_0RF0LG_1RA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7601_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1LA---_0RF0LG_1RA1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7601_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1LA0LA_0RF0LG_1RA1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7601_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1LA0LG_0RF1LE_1RA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7601_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1LA0LG_0RF1RC_1RA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7601_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RC_1LA0RF_1RD---_1RG0LA_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LC_1RA0LF_1LD---_1LG0RA_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7601_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RF_0RE0LF_1LF1LB_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LF_0LE0RF_1RF1RB_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7601_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RF_1LA0LB_1RB1LA_0LG1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LF_1RA0RB_1LB1RA_0RG1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7601_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RF_1LA0LB_1RB1LE_1LD1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LF_1RA0RB_1LB1RE_1RD1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7601_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RG_0RE0LF_1LF0RG_0LA---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LG_0LE0RF_1RF0LG_0RA---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7601_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RG_0RE0LF_1LF1RB_0LA---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LG_0LE0RF_1RF1LB_0RA---_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
