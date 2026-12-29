(* SBC7_2551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2551_00 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0RD_1LE0RF_0LC0RB_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2551_01 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0RD_1LE0RF_0LC0RB_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2551_02 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0RD_1LE0RF_0LC0RB_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2551_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0RD_1LE0RF_0LC0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2551_04 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RC_1RE0LA_0RB0LG_0RG---_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2551_05 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RC_1RE0LA_0RB1LA_0RG---_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2551_06 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RC_1RE0LA_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2551_07 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LD0RD_0LE1LG_1RF1LC_0RC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LF_1RD0LD_0RE1RG_1LF1RC_0LC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2551_08 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LE0RD_0RB0LG_1LA---_1LG1RF_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LF_1RE0LD_0LB0RG_1RA---_1RG1LF_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2551_09 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LE0RD_0RB0LG_1LA---_1LG1RF_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LF_1RE0LD_0LB0RG_1RA---_1RG1LF_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_2551_10 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RA0RD_1LE0LC_1LA---_0RB1RG_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_2551_11 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RA0RD_1LE0LC_1LA---_0RB1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2551_12 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RA1LD_1LE0RB_0LC0RA_0RD0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2551_13 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RA1LD_1LE0RB_0LC0RA_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2551_14 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RA1LD_1LE0RB_0LC0RA_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
