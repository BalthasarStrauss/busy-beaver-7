(* SBC7_7361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7361_00 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_0RE0LB_1LF0RF_0LG1RD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LG_0LE0RB_1RF0LF_0RG1LD_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7361_01 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1LE0LB_1RF0LF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LG_1RE0RB_1LF0RF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7361_02 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1LE0LB_1RF1LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LG_1RE0RB_1LF1RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7361_03 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1LE0LB_1RF1LC_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LG_1RE0RB_1LF1RC_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7361_04 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0RB_0RF0LC_1LC1RD_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7361_05 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0RB_0RF0RE_1LB1RD_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7361_06 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE1LC_0RF0LC_1RA1RD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7361_07 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE1RB_0RF0LC_1LC1RD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7361_08 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE1RB_0RF0LC_1LC1RD_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7361_09 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE1RB_0RF0LC_1RA1RD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7361_10 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE1RB_0RF0RE_1LB1RD_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_7361_11 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_0RE0LA_1RF0LG_0RG1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_7361_12 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_0RE0LA_1RF0RC_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_7361_13 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_0RE0LA_1RF0RE_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7361_14 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_1RD1RE_0RF0RG_0RB0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
