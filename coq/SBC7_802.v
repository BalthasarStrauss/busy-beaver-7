(* SBC7_802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_802_00 : ~halts (TM_from_str "1RB---_1LC1LD_0LA0RD_1LF1RE_0RD1RG_0LB0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA0LD_1RF1LE_0LD1LG_0RB0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_802_01 : ~halts (TM_from_str "1RB---_1LC1LD_0LA0RD_1LF1RE_0RD1RG_0LB0LF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA0LD_1RF1LE_0LD1LG_0RB0RF_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_802_02 : ~halts (TM_from_str "1RB---_1LC1LD_0LA1RB_0LF0RE_1LG1RF_0RE0LG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA1LB_0RF0LE_1RG1LF_0LE0RG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_802_03 : ~halts (TM_from_str "1RB---_1LC1LD_0LB1LA_1RE1LD_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_802_04 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0LD_0LE1LC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_05 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0LD_1RE1LG_0RB0LF_0LD0RD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0RD_1LE1RG_0LB0RF_0RD0LD_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RB_1RE1LG_0RB0LF_0LD0RD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LB_1LE1RG_0LB0RF_0RD0LD_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_802_07 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_0LE1LC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_08 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF0LG_0RB0LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF0RG_0LB0RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_09 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF0LG_0RB0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF0RG_0LB0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_10 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF0LG_0RB0LC_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF0RG_0LB0RC_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_11 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF0LG_0RB0LC_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF0RG_0LB0RC_0LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_12 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_13 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_802_14 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
