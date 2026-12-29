(* SBC7_3998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3998_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3998_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3998_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3998_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1RF0RA_0LC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1LF0LA_0RC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_3998_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1RF0RA_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1LF0LA_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3998_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LD_1RB0RE_1LF0RC_0LG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RD_1LB0LE_1RF0LC_0RG---_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101011 d1=101111 d1a=10111 *)
Lemma sbc7_3998_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LD_1RB0RE_1LF0RC_0LG---_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RD_1LB0LE_1RF0LC_0RG---_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [0;0;1;0;0;1] [1;0;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3998_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RB_0LE0RC_1RC0LG_1LB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LB_0RE0LC_1LC0RG_1RB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3998_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RB1LE_0RB0LC_0LE1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LD_1LB1RE_0LB0RC_0RE1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
