(* SBC7_5305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5305_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RA1LD_0LE0RF_0LF0RC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_1LA1RD_0RE0LF_0RF0LC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5305_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RA1LD_0LE0RF_0LF0RF_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_1LA1RD_0RE0LF_0RF0LF_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5305_02 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF0LB_1RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_03 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF0LB_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_04 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5305_05 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF1LA_1RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF1LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF1RA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_08 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_09 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF1RC_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5305_10 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LD_1LB0RE_1RF1RE_0RG0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5305_11 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LD_1LB0RE_1RF1RE_0RG0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5305_12 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LD_1LB0RE_1RF1RE_1RG0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5305_13 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RF1LD_0LE0LA_1RF0LG_1LG1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_1LF1RD_0RE0RA_1LF0RG_1RG1LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_5305_14 : ~halts (TM_from_str "1RB0RC_1LC1LB_0LA1LD_1LE---_1RF0LB_1LF0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_0RA1RD_1RE---_1LF0RB_1RF0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
