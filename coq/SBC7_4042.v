(* SBC7_4042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4042_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_1RE0LC_1RC1LG_1LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4042_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_1RE0LC_1RC1LG_1LA0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4042_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_1RE0LC_1RC1LG_1LA0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4042_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_1RE0LC_1RC1LG_1RB0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4042_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_1RE0LC_1RC1LG_1RB0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4042_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LB0LD_0LD1LF_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RB0RD_0RD1RF_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_4042_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LC---_1LC0RG_0LB0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RC---_1RC0LG_0RB0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_4042_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LC---_1LC0RG_0LB0LE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RC---_1RC0LG_0RB0RE_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_4042_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LC---_1LC0RG_0LE0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RC---_1RC0LG_0RE0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_4042_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LC---_1LC0RG_0LE0LE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RC---_1RC0LG_0RE0RE_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_4042_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LC---_0RA1RF_0LB0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RC---_0LA1LF_0RB0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_4042_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LC---_0RA1RF_0LB0LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RC---_0LA1LF_0RB0RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4042_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LC---_1RB1RF_1LG0LB_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RC---_1LB1LF_1RG0RB_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_4042_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LC0LC_0RG1RF_0LB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RC0RC_0LG1LF_0RB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_4042_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LC0LG_0RA1RF_0LB0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RC0RG_0LA1LF_0RB0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
