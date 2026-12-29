(* SBC7_7419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_7419_00 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1LC_0RE0LA_1RF0RE_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_7419_01 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1LC_0RE0LA_1RF1RE_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7419_02 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_0LC0LC_1RE1RF_0RG0RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7419_03 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_0LC0LC_1RE1RF_0RG0RD_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7419_04 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_0LC0RC_1RE1RF_0RG0LC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7419_05 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_0LC0RC_1RE1RF_0RG0RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7419_06 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_1LE0RF_0RF0LG_1LG1RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RE1RD_1RE0LF_0LF0RG_1RG1LE_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7419_07 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_1RC0LC_1RE1RF_0RG0LC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7419_08 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1LD_1RC0LC_1RE1RF_0RG0RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7419_09 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1RD_0LA0LE_1RF1LE_1RG0RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7419_10 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1RD_0RC0LF_0RF0LG_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RE1LD_0LC0RF_0LF0RG_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7419_11 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1RD_0RC1RC_0RF0LG_1LG0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RE1LD_0LC1LC_0LF0RG_1RG0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7419_12 : ~halts (TM_from_str "1RB1LC_0LC---_0LF1LD_0RE0LB_1LG0RC_1RD1LE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RF1RD_0LE0RB_1RG0LC_1LD1RE_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7419_13 : ~halts (TM_from_str "1RB1LC_0LC---_0LF1RD_0RE0RB_1LC1RF_0RG1RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7419_14 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE---_1LF0RF_0LA0RD_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RG1LD_0LE---_1RF0LF_0RA0LD_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
