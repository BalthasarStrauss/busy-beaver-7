(* SBC7_1684.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1684) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_00 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1684_01 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD0RF_1LE1RD_1RE1RF_0RG1LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_02 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1684_03 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0LG1RA_0RF---_1LC0RD_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0RG1LA_0LF---_1RC0LD_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1684_04 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LB0RE_1RE1LD_1LC1RF_0RG1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_05 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LD1LD_0LA0RE_1LD1RF_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1684_06 : ~halts (TM_from_str "1RB0LB_1RC0LD_0RD0LG_0RE0RF_1LF1RA_0LG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1684_07 : ~halts (TM_from_str "1RB0LB_1RC0LD_0RD0LG_0RE1LE_1LF1RA_0LG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1684_08 : ~halts (TM_from_str "1RB0LB_1RC0LD_0RD1RF_1RE1LF_1LA0RC_0RG1RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_09 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_10 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RE_1LB0LD_1RF0RC_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_11 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RF_1LG1LE_0RF0LA_0LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LF_1RG1RE_0LF0RA_0RA0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_12 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RG_1LC1LE_1LF0LA_0RC---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LG_1RC1RE_1RF0RA_0LC---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_13 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB1RE_1LB0LD_1LF---_1RA0RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1684_14 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB1RE_1LB0RE_1LF---_1RA0RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
