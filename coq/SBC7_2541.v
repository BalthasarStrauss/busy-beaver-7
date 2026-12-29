(* SBC7_2541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2541_00 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RG1LD_1LE1RF_0LF0RA_0RB1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2541_01 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RG1RD_1LE1RF_0LF0RA_0RB1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2541_02 : ~halts (TM_from_str "1RB0LD_0LC1LA_1LA1LC_0LE0RF_1LF1RA_1RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1RA1RC_0RE0LF_1RF1LA_1LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2541_03 : ~halts (TM_from_str "1RB0LD_0LC1LA_1LE0LD_0RB0RE_1RF0LG_---0RG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1RE0RD_0LB0LE_1LF0RG_---0LG_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2541_04 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RD0RC_1LE1RF_1RC1LA_0RA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2541_05 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RD0RC_1LE1RG_1RC1RF_---1LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2541_06 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RF1LA_1LE0LB_1LB0RG_0RE---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1LF1RA_1RE0RB_1RB0LG_0LE---_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2541_07 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RG1LA_1LE0LF_1LF0RF_0LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1LG1RA_1RE0RF_1RF0LF_0RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2541_08 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LE_0LB---_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2541_09 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RE0LD_1LA---_1RF0RG_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2541_10 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RE0LD_1LA0RF_1RF---_1RD1RG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2541_11 : ~halts (TM_from_str "1RB0LD_0LC1LC_0LF0RD_0RE1LB_1LA1RA_1RA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RC_0RF0LD_0LE1RB_1RA1LA_1LA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2541_12 : ~halts (TM_from_str "1RB0LD_0LC1LD_0LA1RD_0RE0RF_1LC1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2541_13 : ~halts (TM_from_str "1RB0LD_0LC1LD_1LE0RD_0LE1LB_0RF0LG_1RC1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RD_1RE0LD_0RE1RB_0LF0RG_1LC1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2541_14 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
