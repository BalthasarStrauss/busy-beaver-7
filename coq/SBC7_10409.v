(* SBC7_10409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_06 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10409_07 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE1LD_0RE0RE_1RA0LB_1RD---_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10409_08 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE1LD_0RE0RE_1RA0LB_1RD---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_10409_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE1LD_0RE0RE_1RA0LB_1RD---_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_10409_10 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0LE0RA_1LA0RF_1RG---_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010111 d1a=- *)
Lemma sbc7_10409_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0LE0RF_1LA1LD_1RC0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_1RE0LA_0RB---_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10409_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_1RE0LA_0RB---_0RG1RE_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10409_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RD0LC_0LE1LD_1LA---_0RA0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0LD0RC_0RE1RD_1RA---_0LA0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
