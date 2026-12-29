(* SBC7_108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_108_00 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_108_01 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE0LG_1RF1RC_1RB1RA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_108_02 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LC_1RA1RA_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_108_03 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LC_1RA---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_108_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1RA0LF_0RD0RA_0LG1RB_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_108_05 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_0LF0RE_1LF0RC_1RG0LE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_108_06 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RG0RB_1RF0LF_0RB0LC_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_108_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RG0RE_0LF0LC_1LG1LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0LG0LE_0RF0RC_1RG1RB_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_108_08 : ~halts (TM_from_str "1RB---_1LC1RD_0RC0LD_1LE0RF_1RD0LB_1RG0LA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LC0RD_1RE0LF_1LD0RB_1LG0RA_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_108_09 : ~halts (TM_from_str "1RB---_1LC1RD_0RE0RB_1RC0RG_1LF0LA_0LG1LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LE0LB_1LC0LG_1RF0RA_0RG1RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_108_10 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1LC_1RF1RE_1LG0RF_1LG0RD_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_108_11 : ~halts (TM_from_str "1RB---_1LC1RD_1LD1RC_0LF1LE_0RG0LD_1LA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RD1LC_0RF1RE_0LG0RD_1RA0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_108_12 : ~halts (TM_from_str "1RB---_1LC1RD_1LD1RC_0LF1LE_0RG0LD_1LA0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RD1LC_0RF1RE_0LG0RD_1RA0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_108_13 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RB_1LE0RD_0RB0LC_1RD0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF0LB_1RE0LD_0LB0RC_1LD0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_108_14 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LA_1LE0RD_0RB0LC_1RD0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF1RA_1RE0LD_0LB0RC_1LD0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
