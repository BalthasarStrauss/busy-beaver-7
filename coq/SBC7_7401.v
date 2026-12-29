(* SBC7_7401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_7401_00 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD0LB_---1RE_1LD1RF_1LC1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_7401_01 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD0LB_---1RE_1RF0LD_1LC1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_7401_02 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD0LB_---1RE_1RF1RF_1LC1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_7401_03 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD0LE_1RE1LF_0RF---_1LB0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD0RE_1LE1RF_0LF---_1RB0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_7401_04 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD0RD_1RE0RF_0RF0RG_1LB1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=011010 d1a=01101 *)
Lemma sbc7_7401_05 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD0RD_1RE0RF_1LF0RG_1LB1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7401_06 : ~halts (TM_from_str "1RB1LC_0LA1LC_0RD0RB_1LE1RC_0LF0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RC_0LD0LB_1RE1LC_0RF0RG_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7401_07 : ~halts (TM_from_str "1RB1LC_0LA1LC_0RD0RB_1LG0LE_0RF---_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RC_0LD0LB_1RG0RE_0LF---_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7401_08 : ~halts (TM_from_str "1RB1LC_0LA1LC_1RD1LE_---0LE_1RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7401_09 : ~halts (TM_from_str "1RB1LC_0LA1LD_0LD0LG_1RE0LF_1LF1RF_0RD1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RD_0RD0RG_1LE0RF_1RF1LF_0LD1RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7401_10 : ~halts (TM_from_str "1RB1LC_0LA1LD_0RB0LC_1RE0RG_1LC0RF_1RD0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7401_11 : ~halts (TM_from_str "1RB1LC_0LA1LD_0RB0LC_1RE0RG_1LC0RF_1RD0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7401_12 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD---_1LE0LB_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7401_13 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD---_1RE0LB_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_7401_14 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD0LD_1LF0RE_0RD0RC_1LB0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RD_1LD0RD_1RF0LE_0LD0LC_1RB0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.
