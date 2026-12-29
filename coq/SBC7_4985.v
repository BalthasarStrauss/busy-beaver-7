(* SBC7_4985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_1LC---_1LF0RC_1LG1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_01 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_1LC---_1LF0RC_1RG1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_1LC0RG_0LF0LD_1RB1LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_03 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LF_0LE---_1LG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LF_0LE---_1RG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LE_0LC---_1RF1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_06 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LE_0LC---_1RF1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_07 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RD_0LE---_1LG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_08 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RD_0LE---_1RG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4985_09 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RF_1LE1LE_0LF1LB_1RG0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4985_10 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RF_1LE1LE_0LF1LB_1RG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_11 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RG_1LE1LE_1LF0LD_1RB1LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4985_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RG_1LE1LE_1RF0LD_1RB1LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4985_13 : ~halts (TM_from_str "1RB0RB_0RC1RB_0LD0RG_0LE---_1RC0LF_1LE1LF_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4985_14 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_0LE0LF_1LA1RE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_0RE0RF_1RA1LE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
