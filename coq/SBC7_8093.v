(* SBC7_8093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_8093_00 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1LC_1LE0RG_0LF---_1LA0LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1RC_1RE0LG_0RF---_1RA0RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8093_01 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1LC_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1RC_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8093_02 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_0LA0LE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_0RA0RE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8093_03 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_0LA0LE_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_0RA0RE_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8093_04 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_0LA0LE_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_0RA0RE_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8093_05 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_0LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_0RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_8093_06 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_1LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_1RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8093_07 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_1LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_1RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_8093_08 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_1LA0LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_1RA0RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8093_09 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RD_1LE1LB_0LF0RG_0LA0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LD_1RE1RB_0RF0LG_0RA0RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8093_10 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RD_1LE1LB_0LF0RG_0LA0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LD_1RE1RB_0RF0LG_0RA0RE_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8093_11 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RD_1LE1LB_0LF1RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LD_1RE1RB_0RF1LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8093_12 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RD_1LE1LB_0LF1RG_0LA0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LD_1RE1RB_0RF1LG_0RA0RE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8093_13 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RG_1LE1LB_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LG_1RE1RB_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8093_14 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RG_1LE1LG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LG_1RE1RG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
