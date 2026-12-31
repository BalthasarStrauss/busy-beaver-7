(* SBC7_10462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_00 : ~halts (TM_from_str "1RB1RA_0LC1LF_0LF0RD_1RE0LC_0RB0RA_1LD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_0RF0LD_1LE0RC_0LB0LA_1RD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_01 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0LC0LG_0RA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0RC0RG_0LA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_02 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RF0LD_1LE0RC_0RF0LG_0RA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RF_1LF0RD_1RE0LC_0LF0RG_0LA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10462_03 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RE1LD_0LE0RF_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LE1RD_0RE0LF_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_04 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_0LC0LB_0RA---_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_0RC0RB_0LA---_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_05 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_0RF0LB_0RA1LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_0LF0RB_0LA1RB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_06 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_1LC0LB_0RA0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_1RC0RB_0LA0LD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10462_07 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RG_0LC0LB_0RA---_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LG_0RC0RB_0LA---_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10462_08 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RG1RD_1LE---_1LA0LF_0LG1LE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10462_09 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RG1RD_1LE---_1LG0LF_0LG1LE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10462_10 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RG1RD_1LE---_1RA0LF_0LG1LE_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10462_11 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RG1RD_1LE---_1RA0LF_0LG1LE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10462_12 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RG1RD_1LE---_1RG0LF_0LG1LE_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10462_13 : ~halts (TM_from_str "1RB1RA_0LC1RC_1RF1RD_1LD0LE_1LA1LD_0RG0RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10462_14 : ~halts (TM_from_str "1RB1RA_0LC1RC_1RF1RD_1LD0LE_1LA1LD_1RG0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
