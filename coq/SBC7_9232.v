(* SBC7_9232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9232_00 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA0LG_1LF0RD_1LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA0RG_1RF0LD_1RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9232_01 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA0RB_0LF---_1LG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA0LB_0RF---_1RG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9232_02 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA0RB_0LF---_1LG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA0LB_0RF---_1RG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9232_03 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1LA_0LF0RC_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1RA_0RF0LC_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9232_04 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1LA_0LF0RG_1RC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1RA_0RF0LG_1LC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9232_05 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1LA_0LF0RG_1RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1RA_0RF0LG_1LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9232_06 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1LA_0LF0RG_1RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1RA_0RF0LG_1LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_9232_07 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1LB_1LF0RD_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1RB_1RF0LD_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9232_08 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1LG_1LF0RD_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1RG_1RF0LD_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9232_09 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_0LA1RB_1LF0RD_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_0RA1LB_1RF0LD_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_9232_10 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_1LA---_0LF0RG_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_1RA---_0RF0LG_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_9232_11 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_1LA---_0LF0RG_0RC0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_1RA---_0RF0LG_0LC0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_9232_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RB_1LA---_0LF0RG_0RC0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LB_1RA---_0RF0LG_0LC0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_9232_13 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RD_0LA1RA_1LF0RG_1LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LD_0RA1LA_1RF0LG_1RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=11 *)
Lemma sbc7_9232_14 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RE_0LA---_1LF0RG_1LA0LD_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LE_0RA---_1RF0LG_1RA0RD_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
