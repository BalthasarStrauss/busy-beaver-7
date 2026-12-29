(* SBC7_5007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5007_00 : ~halts (TM_from_str "1RB0RB_1LC0RF_---0LD_1LE0RF_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_---0RD_1RE0LF_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5007_01 : ~halts (TM_from_str "1RB0RB_1LC0RF_---0LD_1LE1LE_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_---0RD_1RE1RE_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5007_02 : ~halts (TM_from_str "1RB0RB_1LC0RF_---0RD_1RG1LE_1RF0LE_1LD0RG_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5007_03 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD1RA_0LE1LC_1RA---_0LE0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5007_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD1RA_0LE1LC_1RA---_0LE0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5007_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LG1RD_1RF1LE_0LA0LD_1RC1RA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5007_06 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RD0RA_1RB0LE_1LD1RC_1RG---_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1010 d1a=- *)
Lemma sbc7_5007_07 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RG0LD_1LE1LD_1RB0LE_1RE1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_0LG0RD_1RE1RD_1LB0RE_1LE1LC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5007_08 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RG1LD_0LE---_1RF0LC_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5007_09 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD0RD_1LE0LC_1LF0LG_1RA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD0LD_1RE0RC_1RF0RG_1LA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_5007_10 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_1LE---_1RA0LB_0RG1LA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_1RE---_1LA0RB_0LG1RA_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_5007_11 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_1LE---_1RA0LB_0RG1LA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_1RE---_1LA0RB_0LG1RA_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5007_12 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0RD_1RG0LC_1RB0LE_1RC---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5007_13 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LG1RD_1RF1LE_0LA0LD_1RC1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5007_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
