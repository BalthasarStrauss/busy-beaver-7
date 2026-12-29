(* SBC7_3551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3551_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1LC0LD_1RF1RE_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3551_01 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1LC0LD_1RG1RF_1RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3551_02 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1LC0LD_1RG1RF_1RG---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3551_03 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1LC1RG_1RF1RE_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3551_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE1RD_---1RE_1LF0RA_1RG0LF_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3551_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE1RD_---1RE_1LF0RA_1RG0LF_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3551_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD0LD_0RE0RA_0LB1RF_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3551_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD0LD_0RE0RA_0LB1RF_0RD1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3551_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD0LD_0RE0RA_0LF1RG_1LC---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3551_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0RD_1LA0RD_0LF1RG_0RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE0LD_1RA0LD_0RF1LG_0LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3551_10 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0RD_1LA0RE_0LF1RG_0RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE0LD_1RA0LE_0RF1LG_0LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3551_11 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE1RD_0RC1LB_0LF1RG_1RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE1LD_0LC1RB_0RF1LG_1LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_3551_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1LC0LB_---1LF_1RF0RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_3551_13 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1LC0LD_---1LF_1RF0RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3551_14 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1LC1LG_---1RF_1RA0RC_1LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
