(* SBC7_4989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_4989_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4989_01 : ~halts (TM_from_str "1RB0RB_0RC1RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4989_02 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD---_0RE0RA_1LF0LE_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4989_03 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4989_04 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LA---_1RE0RA_0LE0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4989_05 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_0RE0RA_1LF0LE_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4989_06 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE0RA_0LD0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4989_07 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE0RA_0LD0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4989_08 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4989_09 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD0RG_0RE0RC_1RC0LF_1LE1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4989_10 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1RB_0LE---_1LB1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LD_1RD1LB_0RE---_1RB1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4989_11 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1RB_0LE---_1RB1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4989_12 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1RF_0LE---_1RB0LB_1RG0RA_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4989_13 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1RF_0LE1LG_1RB0LB_0RD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4989_14 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1RG_0LE---_0RF0LB_0LA1RF_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
