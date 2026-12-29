(* SBC7_6107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_6107_00 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LE1LD_1LB---_1LF1LF_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_1RE1RD_1RB---_1RF1RF_1LG0RD_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6107_01 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_0RG0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6107_02 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_0RG0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6107_03 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_1RG0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6107_04 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RD1LB_1LE---_1RF1LB_0RG0RA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6107_05 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RD1LB_1LE---_1LB1RF_0RG0RA_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6107_06 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RD1LB_1LE---_1LC1RF_0RG0RA_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_07 : ~halts (TM_from_str "1RB0RF_0LC0LC_---1LD_0LE1LD_1RE1RA_0RG0RE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_08 : ~halts (TM_from_str "1RB0RF_0LC0LC_---1LD_0LE1LD_1RF1RA_1RG0RG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6107_09 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LA1LD_1RE1LA_1RA1RD_0RG0LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_10 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_0RE1RG_1LF---_1RD0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_11 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_0RE1RG_1LF---_1RD0RG_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_12 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_0RG0RD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_13 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_0RG0RD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6107_14 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_0RG0RD_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
