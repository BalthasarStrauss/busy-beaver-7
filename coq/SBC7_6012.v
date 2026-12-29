(* SBC7_6012.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6012) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1RG0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1RG0LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6012_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF0RA_1RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF0RA_1RC1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_6012_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LC_0RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_6012_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LC_0RF0LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6012_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LC_0RF1LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6012_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LC_1RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6012_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LC_1RF0LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6012_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LC_1RF1LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LF_0RB0RC_0LG1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RD_1RA1RF_0LB0LC_0RG1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6012_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1LF_0RB1LA_0LG1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RD_1RA1RF_0LB1RA_0RG1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_6012_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA1RD_0RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.
