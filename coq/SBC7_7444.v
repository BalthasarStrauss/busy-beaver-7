(* SBC7_7444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_00 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG0RD_1LA0RD_1LF0RD_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG0LD_1RA0LD_1RF0LD_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_01 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG0RD_1LA1LG_1LF0RD_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG0LD_1RA1RG_1RF0LD_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_02 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG0RD_1LA1RG_1LF0RD_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG0LD_1RA1LG_1RF0LD_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_03 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG1RD_0RE1LB_1LF1RD_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG1LD_0LE1RB_1RF1LD_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7444_04 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG1RD_1RE---_1LF0RA_0LB1LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG1LD_1LE---_1RF0LA_0RB1RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat A E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7444_05 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RA1LD_1LE---_1RF0LB_1RG1RE_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LA1RD_1RE---_1LF0RB_1LG1LE_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7444_06 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RA1LD_1LE---_1RF0LB_1RG1RE_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LA1RD_1RE---_1LF0RB_1LG1LE_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7444_07 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7444_08 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RF0LD_1LA---_1RF1RB_1LG1LB_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LF0RD_1RA---_1LF1LB_1RG1RB_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_09 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RF0LD_1LA0RA_1RC---_1RG0LB_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LF0RD_1RA0LA_1LC---_1LG0RB_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_10 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RF0LD_1LA0RA_1RC---_1RG0LB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LF0RD_1RA0LA_1LC---_1LG0RB_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7444_11 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RG1LD_1LA---_1LC0RF_1LB1RB_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0LG1RD_1RA---_1RC0LF_1RB1LB_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LA0LD_0LE---_1RF1RG_0RB0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_13 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LA0LD_0RB0RC_1RD1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7444_14 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LA0LD_1LE0RC_1RF1RG_0RD0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
