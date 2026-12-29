(* SBC7_4300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4300_00 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LC0RD_1RE---_1LF0RG_1LA0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RC0LD_1LE---_1RF0LG_1RA0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_4300_01 : ~halts (TM_from_str "1RB0LG_0LC0RG_0RA0LD_1RE1LC_1RF---_0RG0RE_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_4300_02 : ~halts (TM_from_str "1RB0LG_0LC0RG_0RA0LD_1RE1LC_1RF---_0RG0RF_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4300_03 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4300_04 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4300_05 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4300_06 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LF1RD_1RE---_0LE1RC_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RF1LD_1LE---_0RE1LC_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_4300_07 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LF1RD_1RE---_0LF1RC_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RF1LD_1LE---_0RF1LC_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4300_08 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LF1RD_1RE---_1LF1RC_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RF1LD_1LE---_1RF1LC_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4300_09 : ~halts (TM_from_str "1RB0LG_0LC0RG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4300_10 : ~halts (TM_from_str "1RB0LG_0LC0RG_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4300_11 : ~halts (TM_from_str "1RB0LG_0LC0RG_1RG1RD_0RE---_1LF1RC_0LA0RB_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4300_12 : ~halts (TM_from_str "1RB0LG_0LC0RG_1RG1RD_1LE1RF_0RF0LF_0RB0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4300_13 : ~halts (TM_from_str "1RB0LG_0LC1LA_---0RD_1LE1RG_1LF0LE_1RC0LD_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_---0LD_1RE1LG_1RF0RE_1LC0RD_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4300_14 : ~halts (TM_from_str "1RB0LG_0LC1LA_0LF0RD_0RE---_1LC0RC_1RD1LA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0RF0LD_0LE---_1RC0LC_1LD1RA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
