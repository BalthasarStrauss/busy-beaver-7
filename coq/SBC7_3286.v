(* SBC7_3286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3286_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RG_0RC1RD_1RB1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3286_01 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA1RG_0RC1LC_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3286_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0RA0LA_1RC1LA_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3286_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_0LA---_1RF0RA_1LF0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LG_0RA---_1LF0LA_1RF0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3286_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_0RE0RD_0RC1LF_0LA---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3286_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_0RE0RD_0RC1LF_0LA---_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3286_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_1LA1RF_0LB0RF_1LC---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LG_1RA1LF_0RB0LF_1RC---_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3286_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_1LA1RF_0LB1LF_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LG_1RA1LF_0RB1RF_0LG---_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3286_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_1LE---_1LB1LF_0LE0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LG_1RE---_1RB1RF_0RE0RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3286_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD---_1LD1LE_0LF1RF_0LG0RA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD---_1RD1RE_0RF1LF_0RG0LA_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3286_10 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RA_1LA0LF_1LD0LG_0LA1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0LA_1RA0RF_1RD0RG_0RA1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3286_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RA_1LA0LF_1LD1LG_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0LA_1RA0RF_1RD1RG_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3286_12 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RA_1LA0LF_1LD1LG_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0LA_1RA0RF_1RD1RG_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3286_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RA_1LA0LF_1LD1LG_0LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0LA_1RA0RF_1RD1RG_0RA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_3286_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RB_1LA1RF_1LF0LG_0RB0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.
