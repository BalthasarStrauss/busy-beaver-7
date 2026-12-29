(* SBC7_2840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LE1LB_1LB0LF_0LA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RE1RB_1RB0RF_0RA1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LE1LB_1LF0LF_0LA1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RE1RB_1RF0RF_0RA1LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LE1LB_1RC0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RE1RB_1LC0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF0LE_0RD---_0RB1LA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF0RE_0LD---_0LB1RA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF0LE_0RD---_1RC1LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF0RE_0LD---_1LC1RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2840_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF0LE_0RF---_0RB1LA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF0RE_0LF---_0LB1RA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF0LE_0RF---_1LB1LA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF0RE_0LF---_1RB1RA_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_07 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF0LE_1RF---_0RB1LA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF0RE_1LF---_0LB1RA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2840_08 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_0RC---_0RB1LA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_0LC---_0LB1RA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_09 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_1RC---_0RB1LA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_1LC---_0LB1RA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_10 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_1RC---_0RD1LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_1LC---_0LD1RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_11 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_1RC---_1LB1LA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_1LC---_1RB1RA_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_12 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_1RC---_1LE1LA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_1LC---_1RE1RA_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2840_13 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RB_1LF1LE_1RC---_1RC1LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LB_1RF1RE_1LC---_1LC1RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2840_14 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB0LE_0RE0LF_0LD---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LC_1RB0RE_0LE0RF_0RD---_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
