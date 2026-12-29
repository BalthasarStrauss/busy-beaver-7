(* SBC7_7725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7725_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE1RG_0LB0LE_0RD1LE_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE1LG_0RB0RE_0LD1RE_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7725_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LB_0RE1RG_0LB---_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7725_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LB_0RE1RG_0LB---_1RD1RE_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7725_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LB_0RE1RG_1RA---_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7725_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LC_1LE0RD_0LB1LG_1RB0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RC_1RE0LD_0RB1RG_1LB0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7725_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LD_0RE1RG_0LB---_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7725_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LD_0RE1RG_0LB---_1RD1RE_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_7725_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LE_1RE0LF_1RB0LG_0RC0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RE_1LE0RF_1LB0RG_0LC0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_7725_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LE_1RE0LF_1RB0LG_1RA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RE_1LE0RF_1LB0RG_1LA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_7725_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LE_1RE0LF_1RB0LG_1RE0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RE_1LE0RF_1LB0RG_1LE0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7725_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LG_0RE1RG_0LB---_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7725_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LG_0RE1RG_0LB---_1RD1RE_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_7725_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RA_1RE0LE_1RB0RC_---1RG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_7725_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RA_1RE0LE_1RB0RC_---1RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_7725_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RA_1RE0LE_1RB0RC_---1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.
