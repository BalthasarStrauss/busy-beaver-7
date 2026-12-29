(* SBC7_4941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4941_00 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RE1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4941_01 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF1RD_1LE0LD_---1LC_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_02 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RG0LD_0RE1LF_1LF1RC_0LC---_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_03 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_04 : ~halts (TM_from_str "1RB0RB_0LC1LC_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RC_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_05 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RE1LA_0RA0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LE1RA_0LA0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4941_06 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RF0LD_0LE0RG_1RC1LB_1LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LF0RD_0RE0LG_1LC1RB_1RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4941_07 : ~halts (TM_from_str "1RB0RB_0LC1LF_0RE1LD_0LE1LD_1RA0LA_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RF_0LE1RD_0RE1RD_1LA0RA_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_08 : ~halts (TM_from_str "1RB0RB_0LC1LF_0RG0LD_0LE---_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RF_0LG0RD_0RE---_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4941_09 : ~halts (TM_from_str "1RB0RB_0LC1LF_1RE1RD_0LE---_1LA0LF_0LG0RG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RF_1LE1LD_0RE---_1RA0RF_0RG0LG_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4941_10 : ~halts (TM_from_str "1RB0RB_0LC1LG_0RD1LD_1RE0LF_---0RF_1LG1RA_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RG_0LD1RD_1LE0RF_---0LF_1RG1LA_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4941_11 : ~halts (TM_from_str "1RB0RB_0LC1LG_0RF0RD_1LE1RA_1LF0LE_1RC0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RG_0LF0LD_1RE1LA_1RF0RE_1LC0RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4941_12 : ~halts (TM_from_str "1RB0RB_0LC1LG_1LF1RD_0RE0LC_1LF1RA_0LA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_13 : ~halts (TM_from_str "1RB0RB_0LC1LG_1LG1RD_0RE0LF_1LF1RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RG_1RG1LD_0LE0RF_1RF1LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4941_14 : ~halts (TM_from_str "1RB0RB_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
