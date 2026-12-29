(* SBC7_6139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6139_00 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1LB_0RE1LA_1LF1RC_0RC0RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6139_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1LB_0RE1LA_1LF1RC_0RC0RD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6139_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1RD_1LE0LD_1RA1LC_0RA---_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6139_03 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1RD_1LE0LD_1RA1LC_0RA---_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6139_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1RD_1LE0LD_1RA1LC_0RA---_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6139_05 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1RD_1LE0LD_1RA1LC_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6139_06 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB0RF_0RA---_1LA0RB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB0LF_0LA---_1RA0LB_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6139_07 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB0RF_0RA---_1LA1RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB0LF_0LA---_1RA1LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6139_08 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1LE_0RA---_1LA0RB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1RE_0LA---_1RA0LB_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6139_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1LE_0RA---_1LA0RB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1RE_0LA---_1RA0LB_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6139_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1LE_0RA---_1LA1RE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1RE_0LA---_1RA1LE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6139_11 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1RE_0RD1LA_0LB0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1LE_0LD1RA_0RB0LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6139_12 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1RE_0RD1LA_0LB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1LE_0LD1RA_0RB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6139_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1RE_0RD1LA_0LB1RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1LE_0LD1RA_0RB1LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6139_14 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1RD_1LE0LD_1RA1LC_0RA---_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
