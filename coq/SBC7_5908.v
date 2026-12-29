(* SBC7_5908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5908_00 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF1RB_---1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5908_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1RG_0RF1RB_---1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5908_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1RG_0RF1RB_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5908_03 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1RG_0RF1RB_---1RG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5908_04 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF0LD_0LE0LG_1LC0RD_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5908_05 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF0LD_0LE0LG_1LC1LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5908_06 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF0LD_0LE0LG_1RD1LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5908_07 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF0LD_0LE1RA_1LC0RD_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5908_08 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RG0LD_1RA0LG_0RA0RF_1RC---_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5908_09 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LC0RD_1RA0LE_1LF1RC_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_0RC0LD_1LA0RE_1RF1LC_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5908_10 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LC0RD_1RA0LE_1LF1RC_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_0RC0LD_1LA0RE_1RF1LC_1RD1LG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5908_11 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LD0LD_1RE1LF_1RA---_0RG1RF_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5908_12 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RD1RD_0RA1LE_1RC1RB_0LG1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5908_13 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RG0LD_1LE0LB_1RA1LA_---1RC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5908_14 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LF1RD_0RC0LA_1RD1LC_0LE1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RF1LD_0LC0RA_1LD1RC_0RE1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
