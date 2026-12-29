(* SBC7_6497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6497_00 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6497_01 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0LG_0RC1LF_0LD0RA_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6497_02 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0RB_0RC0LA_0LD1RG_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6497_03 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0RB_0RC1LA_0LD0RA_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_04 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE1LF_0RC1LA_0LD0RA_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_05 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE1LF_0RC1LA_0LD1RA_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_06 : ~halts (TM_from_str "1RB0RG_0LC---_1LG0LD_0LE0RE_1RF1LB_0RG1LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RG0RD_0RE0LE_1LF1RB_0LG1RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6497_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_0LE1RG_0LF1LE_1RF1RD_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1LB_1RF0LD_0LC0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_09 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1LD_1RF0LD_0LC0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_10 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1LD_1RF0LD_0RB0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_11 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1LD_1RF0LD_1RA0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1LF_1RF0LD_0LC0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_13 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1RB_1RF0LD_0LB0RC_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6497_14 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1RB_1RF0LD_0LE0RC_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
