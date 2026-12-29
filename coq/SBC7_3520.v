(* SBC7_3520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_00 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_01 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RB0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LB0RC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RD0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LD0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_03 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RD0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LD0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RD0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LD0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RD0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LD0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_06 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF1LG_1RD0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF1RG_1LD0RC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3520_07 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LE1RD_1LA1RB_1LF---_1RD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RE1LD_1RA1LB_1RF---_1LD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3520_08 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LC1RE_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3520_09 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE0LC_0LF0RA_1RG1RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3520_10 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE0LC_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3520_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE0LC_1LF0RA_1RD0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3520_12 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE0LC_1LF0RA_1RD1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3520_13 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE0LC_1LF0RG_1RD0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3520_14 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE0LC_1LF0RG_1RD1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
