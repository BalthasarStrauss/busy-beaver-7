(* SBC7_10169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10169_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_0LE0RA_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10169_01 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_0LE0RB_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10169_02 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_0LE1RA_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10169_03 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RA1LD_1RE0LG_1RB1LE_1RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=1001 d1a=1 *)
Lemma sbc7_10169_04 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD0RB_1LE0RC_1LA0LD_---0RD_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;0;0;1] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10169_05 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD1LB_0RE1LC_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10169_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RE1LD_1LB0RB_0RD0LB_0LA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LE1RD_1RB0LB_0LD0RB_0RA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10169_07 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RE1LD_1LB0RB_0RD0LB_0RD0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LE1RD_1RB0LB_0LD0RB_0LD0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10169_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RG1LD_0LE0RB_0RF0LB_1LB0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LG1RD_0RE0LB_0LF0RB_1RB0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10169_09 : ~halts (TM_from_str "1RB1LG_0LC1RG_0RD0LD_1LE1LA_0LF0RB_1LA---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10169_10 : ~halts (TM_from_str "1RB1LG_0LC1RG_1LF1RD_0RE---_1LC0RA_1RE1LG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10169_11 : ~halts (TM_from_str "1RB1LG_0RC---_0LC1RD_0RE0LF_1LF0RF_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RC1LD_0LE0RF_1RF0LF_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10169_12 : ~halts (TM_from_str "1RB1LG_0RC---_0LC1RD_0RE0LF_1LF1LB_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RC1LD_0LE0RF_1RF1RB_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10169_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LC1RD_0RE0LF_1LF1LB_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RC1LD_0LE0RF_1RF1RB_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10169_14 : ~halts (TM_from_str "1RB1LG_0RC---_0LC1RD_0RE0LF_1LF1RB_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RC1LD_0LE0RF_1RF1LB_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
