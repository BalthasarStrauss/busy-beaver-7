(* SBC7_4956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4956_00 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RG_0LE---_0RF0LB_0LA1RF_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4956_01 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RG_0LE1RF_0RF0LB_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4956_02 : ~halts (TM_from_str "1RB0RB_0RC0LC_0LD1LG_1RE1LF_0RF0LA_1LB1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RC_0RD1RG_1LE1RF_0LF0RA_1RB1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4956_03 : ~halts (TM_from_str "1RB0RB_0RC0LC_0LD1RG_1RE1LF_0RF0LA_1LC1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RC_0RD1LG_1LE1RF_0LF0RA_1RC1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_04 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE0RB_0RF1LD_0LA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_05 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE0RB_0RG0RF_0LC---_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_06 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE0RB_0RG1RF_1LA---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_07 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE1LG_0RF1LD_0LA1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4956_08 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_0LE0RB_1RB1LD_0RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4956_09 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_0LE1LG_1RB1LD_0RD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_10 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_0LE1LG_1RB1LD_0RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_11 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RG_0LE0RB_1RB1RF_1LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_12 : ~halts (TM_from_str "1RB0RB_0RC0LD_0RD0LA_1LE1RF_0LF0RB_1RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_13 : ~halts (TM_from_str "1RB0RB_0RC0LD_0RD0LA_1LE1RF_0LF0RB_1RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4956_14 : ~halts (TM_from_str "1RB0RB_0RC0LD_0RD0LA_1LE1RF_0LF0RB_1RC1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
