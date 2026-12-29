(* SBC7_4141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_4141_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0LE_1LC1RA_1LD0LC_0RG0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0RE_1RC1LA_1RD0RC_0LG0LF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_4141_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0LE_1LC1RA_1LD0LC_1RD0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0RE_1RC1LA_1RD0RC_1LD0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4141_02 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0LF_1LE0RB_0LA0LB_0RD0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4141_03 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RG_1LE0RB_0RF0LA_1LE1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4141_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RG_1LE0RB_0RF0LA_1LE1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4141_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RF_1LE0RB_0LA0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4141_06 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RF_1LE0RB_0LA0LB_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4141_07 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RF_1LE0RB_0LA0LB_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4141_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_0LD0LA_0LC0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4141_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_0LD0LA_0LC1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4141_10 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_0RF0LA_1LE1RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4141_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_0RF0LA_1LE1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_4141_12 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_1LC0LA_1LE1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_4141_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_1LC0LA_1LE1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4141_14 : ~halts (TM_from_str "1RB0LF_1RC0LE_0LD0RD_1RF1RE_1LB0LE_1RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
