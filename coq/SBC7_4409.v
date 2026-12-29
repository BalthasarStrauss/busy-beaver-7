(* SBC7_4409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_00 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF0RC_0RD0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4409_01 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF0RC_0RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_02 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF0RC_0RD0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_03 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_04 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_05 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RF_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_06 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF1RD_0RD0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_07 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF1RD_0RD0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4409_08 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_0LC1LB_0LF0RE_0RC1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_0RC1RB_0RF0LE_0LC1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4409_09 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_0LC1LB_0LF0RE_0RC1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_0RC1RB_0RF0LE_0LC1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4409_10 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_0LC1LB_1LC0RF_1RE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_0RC1RB_1RC0LF_1LE0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4409_11 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_0LC1LB_1LC0RF_1RE0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_0RC1RB_1RC0LF_1LE0LF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4409_12 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RF1LA_1LC1LE_1RD0RB_1RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_4409_13 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LD1RD_1RA0RE_1LF0RG_0LB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_4409_14 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LD1RD_1RA0RE_1LF0RG_0LB---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.
