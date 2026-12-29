(* SBC7_5571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5571_00 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RE_0LE0RF_1RF1LD_0RC1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5571_01 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_0LE1RA_0LF0LF_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5571_02 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_0LE1RA_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5571_03 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_0LE1RA_0LF1LC_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5571_04 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE1RC_0LF1LE_1RC0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5571_05 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE1RC_0LF1LE_1RC0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5571_06 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE1RC_0LF1LE_1RC0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5571_07 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE1RC_0LF1LE_1RC0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5571_08 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE1RC_0LF1LE_1RG0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5571_09 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RA_0LE1RC_0LF1LE_1RG0LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5571_10 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD1LE_0LE---_1RA0LF_1LG1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5571_11 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD1RA_0LE0RC_0LF1LE_1RG0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5571_12 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD1RA_1LC0LE_---1LF_0LA0LG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5571_13 : ~halts (TM_from_str "1RB0RD_0RC1LA_0RD0LB_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5571_14 : ~halts (TM_from_str "1RB0RD_0RC1LA_0RD0LB_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
