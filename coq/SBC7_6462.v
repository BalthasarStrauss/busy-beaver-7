(* SBC7_6462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110111 d1a=11011 *)
Lemma sbc7_6462_00 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0LF_1LA1LE_1LF0LC_0LC1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0RF_1RA1RE_1RF0RC_0RC1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6462_01 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LB_0RE0RG_1LF0RC_0LB0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6462_02 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LD_0RE0LD_1LF1RA_0LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_03 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LD_0RE0LD_1LF1RG_0LC0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_04 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LD_0RE0LF_1LF1RG_0LC0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6462_05 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LD_0RE1RF_1LF1RA_0LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_06 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LD_0RE1RF_1LF1RG_0LC0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_07 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0LD_0RE1RG_1LF1RA_0LC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_08 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RG_1LE0RB_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_09 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RG_1LE0RB_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6462_10 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD1RF_0RE0RG_1LF0RC_0LB0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6462_11 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LB0RD_1RA0LE_1LD1LA_1RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6462_12 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LB1RD_1RE0RC_1RF1LA_0LE0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6462_13 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LB1RD_1RE0RC_1RF1LA_1LE0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6462_14 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LB1RD_1RE0RC_1RF1LA_1LG0LF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
