(* SBC7_4526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_4526_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_1RG0LE_0LC0LF_1RA1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4526_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4526_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LA0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RA0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4526_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LA0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RA0LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4526_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RC_0LF1LE_1RA0LD_1LA0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LC_0RF1RE_1LA0RD_1RA0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4526_05 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RC_1LF1LE_1LD0LD_1LA0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RA0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_4526_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1RB1LE_---0LA_1RA0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1LB1RE_---0RA_1LA0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_4526_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1RB1LE_---0LA_1RD0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1LB1RE_---0RA_1LD0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4526_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF1RB_0RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4526_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1LC_1LC1RE_1RF0RD_1RG1LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4526_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RC_1LE---_---1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LC_1RE---_---1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4526_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RF_1LE0LD_0LA0RF_0RA1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4526_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RG_1RF0LE_0RD1LF_0RA---_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4526_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0RD_1LE1RA_1LF---_0LA0LA_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4526_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0RG_1RE1LD_0LD0LF_---1LA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
