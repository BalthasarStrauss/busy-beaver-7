(* SBC7_808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_808_00 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1LD_0LE0RF_0RF0LG_1LG0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LE1RD_0RE0LF_0LF0RG_1RG0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_808_01 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1RB_0RF0LB_1LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_808_02 : ~halts (TM_from_str "1RB---_1LC1LD_1RF0LD_1LE0RG_0LC0LE_0RD0RA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LF0RD_1RE0LG_0RC0RE_0LD0LA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_808_03 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1RB_1LB0LE_1LD0RC_1LG0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LF1LB_1RB0RE_1RD0LC_1RG0LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_808_04 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1RB_1LB0LE_1LD0RC_1RB0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LF1LB_1RB0RE_1RD0LC_1LB0LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_808_05 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1LA_1LF0RE_0RC0LD_1RG0LB_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_808_06 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1LA_1LF0RE_0RF0LD_1RG0LB_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_808_07 : ~halts (TM_from_str "1RB---_1LC1LE_0LA0RD_1RG0RE_0LF1LD_1LB0LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RA0LD_1LG0LE_0RF1RD_1RB0RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_808_08 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE0LB_1LA1RF_1LD0RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE0RB_1RA1LF_1RD0LG_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_808_09 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE0LB_1LA1RF_1LD0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE0RB_1RA1LF_1RD0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_808_10 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_0RE0LB_0LF0RG_1RA0RF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_0LE0RB_0RF0LG_1LA0LF_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_808_11 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LD1RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RD1LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_808_12 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LD1RE_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RD1LE_0LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_808_13 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LD1RE_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RD1LE_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_808_14 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LD1RE_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RD1LE_0LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
