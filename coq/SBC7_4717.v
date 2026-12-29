(* SBC7_4717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RE0LE_1LG1LF_1RB---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LE0RE_1RG1RF_1LB---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RE0LF_---1LA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LE0RF_---1RA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RE0LF_1LA0LD_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LE0RF_1RA0RD_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RE0LF_1RA1LE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LE0RF_1LA1RE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RE0LF_1RB1LE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LE0RF_1LB1RE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_4717_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LA0LE_1LF1RC_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RA0RE_1RF1LC_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B D F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_0RF---_1LG1RB_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_0LF---_1RG1LB_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_1RD---_1LG0RA_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_1LD---_1RG0LA_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_1RF---_1LG0LA_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_1LF---_1RG0RA_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_1RF---_1LG0LB_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_1LF---_1RG0RB_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_0LF---_1RG0LC_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_0RF---_1LG0RC_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_0LF0LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_0RF0RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4717_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_0LF0LG_0RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_0RF0RG_0LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4717_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_0LF0RA_0RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_0RF0LA_0LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4717_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_0LF0RA_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_0RF0LA_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
