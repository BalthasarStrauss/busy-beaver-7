(* SBC7_6646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6646_00 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1RF_1RE0LE_1LC0RA_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD1LF_1LE0RE_1RC0LA_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6646_01 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1RF_1RE0LE_1LC0RA_0RA0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD1LF_1LE0RE_1RC0LA_0LA0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6646_02 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RA1LD_0LE1LD_1RF1RA_1RE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6646_03 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE0LA_0LA1RF_1RD1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6646_04 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE0LA_1LG1RF_1RD1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6646_05 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE1LF_0LA1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6646_06 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6646_07 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD1LD_0LE1LD_1RF1RA_1RE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_6646_08 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RD1LA_1RE0LC_1LF0RA_1RD0LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6646_09 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RD1LD_0LE0RA_1LF0RE_1RD0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6646_10 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RD1LD_0LE0RA_1LF0RE_1RD0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6646_11 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RE1RD_1RE0LF_1LD0RA_1LD1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6646_12 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RF1LD_0LE0RA_1RC0LC_0LA1RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6646_13 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6646_14 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LE0RD_1LA1RB_1LF---_0LG1LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB0LC_1RE0LD_1RA1LB_1RF---_0RG1RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
