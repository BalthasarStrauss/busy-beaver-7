(* SBC7_4411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010 d1=000 d1a=001 *)
Lemma sbc7_4411_00 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LB_1RE1RA_1RC0LF_0LG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LD0RB_1LE1LA_1LC0RF_0RG1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;0;0] [1;1;1] [0;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4411_01 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LD_1RA0LF_0RA0RC_1RB0LF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4411_02 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LD_1RA1LF_0RA0RC_0LD1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4411_03 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE0LD_1LB1LG_0LC1RF_0RA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE0RD_1RB1RG_0RC1LF_0LA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4411_04 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE0LD_1RA0LA_0RF0RC_1RD0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4411_05 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RG0LD_1RA1LF_---0RD_0LA0LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LG0RD_1LA1RF_---0LD_0RA0RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4411_06 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE0LD_1LB1LE_0RA1RA_0LC1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE0RD_1RB1RE_0LA1LA_0RC1LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4411_07 : ~halts (TM_from_str "1RB0LG_1LC0LF_0RG1RD_---0RE_1LF1RA_0LA0RC_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4411_08 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LD_1LB0RE_0RF0RE_0LA1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RD_1RB0LE_0LF0LE_0RA1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4411_09 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LD_1LB0RE_1RB0RA_0LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RD_1RB0LE_1LB0LA_0RA0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4411_10 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LD_1LB0RE_1RB0RE_0LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RD_1RB0LE_1LB0LE_0RA0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4411_11 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RE0LD_1LB0RA_1RB0RE_0LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LE0RD_1RB0LA_1LB0LE_0RA0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4411_12 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC0LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4411_13 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RE0LD_1LB0RC_0RF0RE_0LA1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LE0RD_1RB0LC_0LF0LE_0RA1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4411_14 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RE0LD_1LB0RC_1LA0RE_0LA0RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LE0RD_1RB0LC_1RA0LE_0RA0LC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
