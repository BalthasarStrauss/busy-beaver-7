(* SBC7_2426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_2426_00 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD1RG_1LF0LE_---0LD_0LA0RG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2426_01 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LE_1LE1LF_0LB0RF_1RC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RE_1RE1RF_0RB0LF_1LC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2426_02 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LF_1LE0RF_0LB1RA_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RF_1RE0LF_0RB1LA_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2426_03 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE1LF_0LB1RA_1RC---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE1RF_0RB1LA_1LC---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2426_04 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE1LF_0LB1RA_1RC---_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE1RF_0RB1LA_1LC---_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2426_05 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA1RA_0RF0LE_1RF0LB_0RG1RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] [0;0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2426_06 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB0RG_1RE0LD_1RF0LA_0RE0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2426_07 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB0RG_1RE0LD_1RF0LA_0RE1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=- *)
Lemma sbc7_2426_08 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB0RG_1RF0LE_0RF0LD_1RE0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_2426_09 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1LF_1LC1RE_0RF0RD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_1RB1RF_1RC1LE_0LF0LD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_2426_10 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1LF_1LC1RE_0RF0RD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_1RB1RF_1RC1LE_0LF0LD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_2426_11 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1LF_1LC1RE_0RF0RD_1LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_1RB1RF_1RC1LE_0LF0LD_1RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2426_12 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1RE_1LG0RA_0RF---_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2426_13 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1RE_1RG0RA_0RF---_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2426_14 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LD0RG_1RE0LD_1RF0LA_0RE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
