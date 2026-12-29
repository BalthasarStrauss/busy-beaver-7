(* SBC7_353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_353_00 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RE_0LE1LG_0RA1RF_0LD0LB_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0RD1LE_0RE1RG_0LA1LF_0RD0RB_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_353_01 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LD_1RE0LA_1LB0RC_0LG0LB_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RD_1LE0RA_1RB0LC_0RG0RB_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_353_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RF_0LF0LA_1RC1LE_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_353_03 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_1LE0LA_1RF0LG_0LE1LE_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LC_1RE0RA_1LF0RG_0RE1RE_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_353_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LB1RD_0RE0LB_0LF0RE_1LG0LA_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RB1LD_0LE0RB_0RF0LE_1RG0RA_0LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LA1LC_---0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RA1RC_---0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LA1LC_1RB0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RA1RC_1LB0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LA1LC_1RB0RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RA1RC_1LB0LF_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LA1LC_1RB0RF_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RA1RC_1LB0LF_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_09 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LF1LC_0LG0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RF1RC_0RG0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_10 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LF1LC_1LA0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RF1RC_1RA0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LF1LC_1LB0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RF1RC_1RB0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LF1LC_1RB0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RF1RC_1LB0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LF1LC_1RB0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RF1RC_1LB0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_353_14 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_0LE0LE_1LF1LC_1RE0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RG_0RE0RE_1RF1RC_1LE0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.
