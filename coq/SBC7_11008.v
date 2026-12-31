(* SBC7_11008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11008_00 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_1LA0LC_0RD1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_11008_01 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD0LC_1LE1RG_0LF---_1LF1LA_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_11008_02 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD0LF_1RE---_1LC1RA_0LG0LC_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11008_03 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD0RA_1RE0LF_1LD1RG_1LE---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11008_04 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11008_05 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11008_06 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11008_07 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11008_08 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD1RB_1LD1LE_0LF1LG_1LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD1LB_1RD1RE_0RF1RG_1RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11008_09 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD0LG_1LE---_1RG0LF_0RG1RA_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11008_10 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD1RF_0LA0RE_---0LC_0RG0RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11008_11 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD1RF_0LA0RE_0RC0LC_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_11008_12 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD---_0LE1RF_1LA1LF_0RA0LG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_11008_13 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD---_0LE1RF_1LA1LF_0RA0LG_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_11008_14 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD---_0LE1RF_1LC1LF_0RA0LG_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.
