(* SBC7_7763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7763_00 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_0LG0RF_0LA0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_0RG0LF_0RA0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7763_01 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_1RG1RD_0LA0RD_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_1LG1LD_0RA0LD_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7763_02 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0RE_1RC0LG_---1RF_1RB0RE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0LE_1LC0RG_---1LF_1LB0LE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7763_03 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0RF_1RE0LF_1RB0RF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0LF_1LE0RF_1LB0LF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7763_04 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0RF_1RE0LF_1RB1RA_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0LF_1LE0RF_1LB1LA_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7763_05 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0RF_1RE0LG_1RB0RF_---1RE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0LF_1LE0RG_1LB0LF_---1LE_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7763_06 : ~halts (TM_from_str "1RB1LC_1LB1LC_0LD0LG_1LE0RD_0RF---_0RB1RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_0RD0RG_1RE0LD_0LF---_0LB1LF_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7763_07 : ~halts (TM_from_str "1RB1LC_1LB1LC_1RD1LE_---0LE_1RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011100 d1=011110 d1a=01111 *)
Lemma sbc7_7763_08 : ~halts (TM_from_str "1RB1LC_1LB1RA_0LG1RD_0LE0RE_0RF0LD_1RG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7763_09 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LE0RD_0RG0LC_1RF0LA_1RC1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7763_10 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RE_0LA0LG_0RD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LE_0RA0RG_0LD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7763_11 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RE_0LA0RG_1LD0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LE_0RA0LG_1RD0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7763_12 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RE_0LA0RG_1LD0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LE_0RA0LG_1RD0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7763_13 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RE_0LA0RG_1LD0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LE_0RA0LG_1RD0RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7763_14 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RG_0LA---_0RD0LE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LG_0RA---_0LD0RE_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
