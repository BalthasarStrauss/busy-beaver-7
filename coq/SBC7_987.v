(* SBC7_987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_987_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RG1LE_0RF1RB_0RG0LC_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_987_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RG1LE_0RF1RB_0RG0LF_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_987_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_1LE1LE_0LD0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_1RE1RE_0RD0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_987_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_0LA0LE_1RA1LF_0RG1RD_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_987_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LA0LE_1RB1LF_0LG0LC_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_987_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RB0LC_0RG0LB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_987_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RB0LD_0RG0LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_987_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RB0LF_0RG0LB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_987_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RB0LG_0RG0LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_987_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_1RB0LC_1RG0RA_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_1LB0RC_1LG0LA_1LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_987_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1RE0LD_1LB0RA_0RE0LC_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111101 d1a=1111 *)
Lemma sbc7_987_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1RE0LE_1LF1LF_0LG0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=111111 d1a=1111 *)
Lemma sbc7_987_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1RF0LE_1RD1LC_1RB1RD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_987_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0RE1LE_0LG1LA_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0LE1RE_0RG1RA_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_987_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_1RB1LE_0LG1LA_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_1LB1RE_0RG1RA_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
