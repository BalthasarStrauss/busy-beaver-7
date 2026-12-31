(* SBC7_11170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11170_00 : ~halts (TM_from_str "1RB1RC_1LC1RF_0RF1RD_1RG1RE_1LF---_0LD0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11170_01 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG0LF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11170_02 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG0RB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11170_03 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG0RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11170_04 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG1RD_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11170_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG1RD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11170_06 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_1LB0RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_11170_07 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0RA_0RC0LE_1LF1LE_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0LA_0LC0RE_1RF1RE_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11170_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0RC_0LE0RD_0RA1LG_1RD1LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11170_09 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE0LD_1RC1LC_---1LA_0RG1RB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11170_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RB0LD_1LE0LF_1LB1LD_1RA0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LB0RD_1RE0RF_1RB1RD_1LA0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11170_11 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE1LD_0LC0LF_0RA0RE_0RG0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11170_12 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE1LD_0LC1LD_0RB1LA_0RG0RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11170_13 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RA---_0LG0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LA---_0RG0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11170_14 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
