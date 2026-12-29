(* SBC7_6160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6160_00 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LG0LD_1LE0RB_1LF1LD_1RD0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1RG0RD_1RE0LB_1RF1RD_1LD0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=10 d1=11 d1a=- *)
Lemma sbc7_6160_01 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LG1LD_0LE0LC_0LF---_1LC0LG_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1RG1RD_0RE0RC_0RF---_1RC0RG_0LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6160_02 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LD_0RE1LB_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6160_03 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LD_0RE1LB_1LB1RC_0RG0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6160_04 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD1LB_0RE0LA_1LB1RC_0RD0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6160_05 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RE1LD_1LB0RB_0RD---_0LG0LA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LE1RD_1RB0LB_0LD---_0RG0RA_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_6160_06 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RE1LD_1LB1LE_0RA---_1LA0LG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LE1RD_1RB1RE_0LA---_1RA0RG_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6160_07 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RE1LD_1LB1LF_0RD0LA_1RE0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LE1RD_1RB1RF_0LD0RA_1LE0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6160_08 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RE1LD_1LB1RE_0RD1LA_---0LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LE1RD_1RB1LE_0LD1RA_---0RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6160_09 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LD1RC_1RG1RE_1LF---_0RA0LB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6160_10 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LE0RD_1LB0RG_1RF0RD_1LB---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6160_11 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LE0RD_1LB0RG_1RF0RF_1LB---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6160_12 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LE0RD_1LB0RG_1RF1RB_1LB---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6160_13 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LA1LD_1LE0LC_1RA0LD_0LB1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RA1RD_1RE0RC_1LA0RD_0RB1LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6160_14 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LA1LD_1LE0LC_1RA0LD_0LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RA1RD_1RE0RC_1LA0RD_0RB1LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
