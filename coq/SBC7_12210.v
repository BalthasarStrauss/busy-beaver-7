(* SBC7_12210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12210_00 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12210_01 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LA0RD_1LE1LD_0LF0RF_1RA1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_0RA0LD_1RE1RD_0RF0LF_1LA1RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12210_02 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12210_03 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12210_04 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12210_05 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LF1RD_1LB0RF_1RF1LB_1RA1RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12210_06 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB0LF_0RF0RE_1LG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12210_07 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB0LG_0RF0RE_1LG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12210_08 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB0LG_0RF0RE_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_12210_09 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB0RA_0RF0RE_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12210_10 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB1LC_0LF0RF_0RC---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1LA0RD_1RB1RC_0RF0LF_0LC---_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12210_11 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB1LC_1RA0RF_0RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1LA0RD_1RB1RC_1LA0LF_0LE---_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12210_12 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB1RB_0RF0RE_1LG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12210_13 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA0LD_1LB1RB_0RF0RE_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12210_14 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA1LD_1LB0RD_---0RF_0RA0LF_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
