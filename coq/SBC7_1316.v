(* SBC7_1316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1316_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_0LE1RA_1RB1LC_0LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_0RE1LA_1LB1RC_0RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1316_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_0LE1RA_1RB1LC_0LE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_0RE1LA_1LB1RC_0RE0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1316_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_0LE1RA_1RB1LC_0LE1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_0RE1LA_1LB1RC_0RE1RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1316_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_0LE1RA_1RB1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_0RE1LA_1LB1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1316_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LA_0LE---_1RB1LF_1RC1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1RA_0RE---_1LB1RF_1LC1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1316_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LA_0LE---_1RB1LF_1RC1LD_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1RA_0RE---_1LB1RF_1LC1RD_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1316_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RB_0RE1RF_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1316_07 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RB_0RE1RF_0RD1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1316_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RB_0RE1RF_0RD1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1316_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RB_0RE1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1316_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RG_0RE1RF_0RD1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1316_11 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RG_0RE1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1316_12 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LF_0LE1RA_1RB1LC_1RB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1RF_0RE1LA_1LB1RC_1LB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1316_13 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LF_0LE1RA_1RB1LC_1RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1RF_0RE1LA_1LB1RC_1LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1316_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RC_0LA1RE_---0RF_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
