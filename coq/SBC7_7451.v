(* SBC7_7451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_00 : ~halts (TM_from_str "1RB1LC_0LC1LC_1LF0RD_0LE1RA_0RC0LF_0LG---_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RC_1RF0LD_0RE1LA_0LC0RF_0RG---_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_01 : ~halts (TM_from_str "1RB1LC_0LC1LD_0LA1RD_0RE0RF_1LC1RA_0LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_02 : ~halts (TM_from_str "1RB1LC_0LC1LD_0LE0RD_1LE1RA_0LF0RG_1RA1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_0RE0LD_1RE1LA_0RF0LG_1LA1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_03 : ~halts (TM_from_str "1RB1LC_0LC1LD_0LG0RD_1LE1RA_0LF---_1RA1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_0RG0LD_1RE1LA_0RF---_1LA1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_04 : ~halts (TM_from_str "1RB1LC_0LC1LD_0LG0RD_1LE1RA_0LF---_1RA1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_0RG0LD_1RE1LA_0RF---_1LA1RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7451_05 : ~halts (TM_from_str "1RB1LC_0LC1LD_0LG1RD_0RE0RD_1LF1RB_0LA---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_0RG1LD_0LE0LD_1RF1LB_0RA---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7451_06 : ~halts (TM_from_str "1RB1LC_0LC1LD_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7451_07 : ~halts (TM_from_str "1RB1LC_0LC1LD_0RF0LD_0LE1RG_1RC1LB_1LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_0LF0RD_0RE1LG_1LC1RB_1RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7451_08 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA0LG_1LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA0RG_1RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7451_09 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA0RG_0LE0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA0LG_0RE0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7451_10 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA0RG_0LE1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA0LG_0RE1LC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_11 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA1LG_0LE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA1RG_0RE0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7451_12 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA1LG_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA1RG_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7451_13 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA1RD_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA1LD_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7451_14 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA1RG_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA1LG_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
