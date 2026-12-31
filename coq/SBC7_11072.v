(* SBC7_11072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11072_00 : ~halts (TM_from_str "1RB1RC_1LA1LA_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_01 : ~halts (TM_from_str "1RB1RC_1LA1LA_0RE1RD_1RE---_0LF0RG_1RG1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11072_02 : ~halts (TM_from_str "1RB1RC_1LA1LA_0RF0RD_0LE0RA_1LF---_1RA0LG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11072_03 : ~halts (TM_from_str "1RB1RC_1LA1LA_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11072_04 : ~halts (TM_from_str "1RB1RC_1LA1LA_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11072_05 : ~halts (TM_from_str "1RB1RC_1LA1LA_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11072_06 : ~halts (TM_from_str "1RB1RC_1LA1LA_1RG1RD_1LE---_0LC0RF_0RG0LD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_07 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LE0RD_1LE1RB_0LF0RG_1RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RE0LD_1RE1LB_0RF0LG_1LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11072_08 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LE1RD_0RC1LF_0RF0LG_1LG0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RE1LD_0LC1RF_0LF0RG_1RG0LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_09 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LF0RD_1LE1RB_0LA0RG_0LE1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RF0LD_1RE1LB_0RA0LG_0RE1RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_10 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LF0RD_1LE1RB_0LA0RG_0LE1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RF0LD_1RE1LB_0RA0LG_0RE1RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_11 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LF0RD_1LE1RB_0LB---_1RG0LE_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RF0LD_1RE1LB_0RB---_1LG0RE_1RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_12 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LG0RD_1LE1RB_0LF---_1RB1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RG0LD_1RE1LB_0RF---_1LB1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11072_13 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LG1RD_1LE1LF_0LB1RF_---0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RG1LD_1RE1RF_0RB1LF_---0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11072_14 : ~halts (TM_from_str "1RB1RC_1LA1LC_0RE0LD_1RE1LA_0RF0LG_1LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
