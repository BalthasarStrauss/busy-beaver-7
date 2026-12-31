(* SBC7_8434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_8434_00 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LF_1LA0RF_1LC0LE_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RF_1RA0LF_1RC0RE_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_8434_01 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LF_1LA0RF_1LC0LG_1LE1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RF_1RA0LF_1RC0RG_1RE1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_8434_02 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LG_1LE0RA_0RG1LF_1LC---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RG_1RE0LA_0LG1RF_1RC---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8434_03 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RC_1LA1RF_1RA0LD_0RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8434_04 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RC_1LA1RF_1RA0LD_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8434_05 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RG_1LA1RF_1RA0LD_0RE0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8434_06 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RC_1LA0RC_1LF1LG_0LD0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1LC_1RA0LC_1RF1RG_0RD0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8434_07 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RD_1LA1RF_0LD0LG_0RB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8434_08 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RD_1LA1RF_0LD0LG_0RB0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8434_09 : ~halts (TM_from_str "1RB1LE_0LB1LC_0LD0LC_1RE0LA_0RF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1RC_0RD0RC_1LE0RA_0LF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8434_10 : ~halts (TM_from_str "1RB1LE_0LB1LC_0LD0RE_0RA---_1LG1RF_0RE1RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1RC_0RD0LE_0LA---_1RG1LF_0LE1LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8434_11 : ~halts (TM_from_str "1RB1LE_0LB1LC_1LD0LG_1RE0LA_1LD0RF_1RE0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1RC_1RD0RG_1LE0RA_1RD0LF_1LE0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8434_12 : ~halts (TM_from_str "1RB1LE_0LB1LC_1LD0LG_1RE0LA_1LD0RF_1RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1RC_1RD0RG_1LE0RA_1RD0LF_1LE0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8434_13 : ~halts (TM_from_str "1RB1LE_0LB1LC_1LD0RE_0RC---_1LG1RF_0RE1RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1RC_1RD0LE_0LC---_1RG1LF_0LE1LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8434_14 : ~halts (TM_from_str "1RB1LE_0LB1LC_1LD0RE_0RE---_1LG1RF_0RE1RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1RC_1RD0LE_0LE---_1RG1LF_0LE1LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
