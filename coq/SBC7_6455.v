(* SBC7_6455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6455_00 : ~halts (TM_from_str "1RB0RF_1RC0RF_0RD0RG_1LC0LE_1LA---_0RB1LG_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6455_01 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RB_---0LE_1LF1LF_0LA0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD0LB_---0RE_1RF1RF_0RA0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_6455_02 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RG_0LE1RD_1LA0RC_0RB0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_6455_03 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RG_0LE1RD_1LA0RC_0RB0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_6455_04 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD1LC_0LE0RC_1LF1LC_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD1RC_0RE0LC_1RF1RC_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_6455_05 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD1LC_0LE0RE_1LF1LC_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD1RC_0RE0LE_1RF1RC_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_6455_06 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD1LC_0LE1LD_1LF0LB_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD1RC_0RE1RD_1RF0RB_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_6455_07 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD1LC_0LE1LD_1LF1LC_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD1RC_0RE1RD_1RF1RC_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6455_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0RE1LE_1LA0RF_0RG0LG_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6455_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0RF0LE_1LD1RE_0RB1LA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6455_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0RF0LE_1LD1RE_0RB1LA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6455_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0RF0LE_1LD1RE_0RB1LA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6455_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0RF0LE_1LD1RE_0RB1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6455_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_1LE1RD_1RA0LD_0LG1RC_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6455_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_1LE1RD_1RA0LD_1RB1RC_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
