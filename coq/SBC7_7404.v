(* SBC7_7404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7404_00 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD---_1LE0RE_1RD1RB_1RE0LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD---_1RE0LE_1LD1LB_1LE0RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7404_01 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD---_1LE0RE_1RD1RB_1RF0LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD---_1RE0LE_1LD1LB_1LF0RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7404_02 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD---_1LF0RE_1RD1RB_1RE0LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD---_1RF0LE_1LD1LB_1LE0RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_7404_03 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD---_1LF0RE_1RD1RB_1RF0LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD---_1RF0LE_1LD1LB_1LF0RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7404_04 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD0LG_1LE0RE_0LF0RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD0RG_1RE0LE_0RF0LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7404_05 : ~halts (TM_from_str "1RB1LC_0LA1LF_1LD0LG_1RE0LA_0LF0RE_0RD1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_1RD0RG_1LE0RA_0RF0LE_0LD1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7404_06 : ~halts (TM_from_str "1RB1LC_0LA1LF_1LD0RB_1RE0LC_1RG1RD_0RD---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7404_07 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD1LC_0RE1RE_0RF0RD_0RG0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7404_08 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1LF0RE_1RD0RG_1LB0LF_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1RF0LE_1LD0LG_1RB0RF_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7404_09 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1LF0RE_1RD1RD_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1RF0LE_1LD1LD_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7404_10 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1RF0RE_1RD1RD_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1LF0LE_1LD1LD_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7404_11 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD0RE_0LB1RA_1LD1RF_0RE0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD0LE_0RB1LA_1RD1LF_0LE0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7404_12 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD0RD_0LE1RF_1RF0RB_0RC0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD0LD_0RE1LF_1LF0LB_0LC0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7404_13 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7404_14 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD1LB_0RE1LB_1RC1RF_1LA0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD1RB_0LE1RB_1LC1LF_1RA0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
