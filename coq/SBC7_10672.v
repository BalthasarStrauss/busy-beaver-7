(* SBC7_10672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10672_00 : ~halts (TM_from_str "1RB1RB_1LB0LC_1LD1RG_1RE0LA_1RG0RF_1RC---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10672_01 : ~halts (TM_from_str "1RB1RB_1LB0RC_0LA0RD_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10672_02 : ~halts (TM_from_str "1RB1RB_1LB0RC_0RD0RD_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10672_03 : ~halts (TM_from_str "1RB1RB_1LB0RC_1LE0RD_1LA1RB_1LF---_0LG1LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0LC_1RE0LD_1RA1LB_1RF---_0RG1RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10672_04 : ~halts (TM_from_str "1RB1RB_1LB0RC_1RD1LD_0LE1LA_0LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0LC_1LD1RD_0RE1RA_0RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10672_05 : ~halts (TM_from_str "1RB1RB_1LB0RC_1RD1LD_1LE0RC_0RF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0LC_1LD1RD_1RE0LC_0LF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10672_06 : ~halts (TM_from_str "1RB1RB_1LB0RC_1RF0LD_1LE---_1LF1LG_0RA1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0LC_1LF0RD_1RE---_1RF1RG_0LA1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10672_07 : ~halts (TM_from_str "1RB1RB_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10672_08 : ~halts (TM_from_str "1RB1RB_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10672_09 : ~halts (TM_from_str "1RB1RB_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10672_10 : ~halts (TM_from_str "1RB1RB_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10672_11 : ~halts (TM_from_str "1RB1RB_1LC---_0LE0RD_0RF0LB_1RF1LC_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10672_12 : ~halts (TM_from_str "1RB1RB_1LC---_0LE0RD_0RF0LB_1RF1RB_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10672_13 : ~halts (TM_from_str "1RB1RB_1LC---_0RA0RD_0RG0LE_0LF1LF_1LD0LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10672_14 : ~halts (TM_from_str "1RB1RB_1LC---_0RA0RD_1LF0LE_1LD0RG_0RG0LE_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
