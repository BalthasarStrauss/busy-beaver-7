(* SBC7_6217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6217_00 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6217_01 : ~halts (TM_from_str "1RB0RF_0RC1RE_1RD0LF_0LE0RG_1LC1RE_0RD1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6217_02 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD---_1LE1LD_1RB0LD_1RE1RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_6217_03 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD0RA_1LE---_0LA0LB_1LG0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_0RD0LA_1RE---_0RA0RB_1RG0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_6217_04 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD0RA_1LE---_0LA0LD_1LG0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_0RD0LA_1RE---_0RA0RD_1RG0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6217_05 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD0RE_1LE---_0LG1RF_0LA0RD_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6217_06 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6217_07 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_1LB0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_1RB0LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6217_08 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE1LG_1LA0LC_0RB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE1RG_1RA0RC_0LB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6217_09 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE1LG_1LA0LC_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE1RG_1RA0RC_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6217_10 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD0LF_1RE0RD_---1LB_1RG1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD0RF_1LE0LD_---1RB_1LG1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6217_11 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD0LF_1RE0RD_---1LC_1RG1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD0RF_1LE0LD_---1RC_1LG1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6217_12 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_6217_13 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6217_14 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD1RG_1LE1LC_0LA0RB_0LD---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
