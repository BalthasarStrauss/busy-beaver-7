(* SBC7_3817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_00 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RE1RD_0RB1LG_0RF---_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3817_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RB0RD_1RD0RG_1LA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3817_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RB0RD_1RD1RG_1LA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RB0RG_1RD0LA_1LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RB0RG_1RD1LC_1LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RB0RG_1RD1RC_1LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RB0RG_1RD1RD_1LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3817_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_0RE---_1RG0LB_1LA1RB_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3817_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RF1LD_1LE0RB_0LC1RA_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1LF1RD_1RE0LB_0RC1LA_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3817_09 : ~halts (TM_from_str "1RB0LF_0LC0RF_0LC0RD_0RE---_1LF1LA_1LG1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_0RC0LD_0LE---_1RF1RA_1RG1LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_3817_10 : ~halts (TM_from_str "1RB0LF_0LC0RF_0LD1LC_1RE---_0LE0RA_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_0RD1RC_1LE---_0RE0LA_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3817_11 : ~halts (TM_from_str "1RB0LF_0LC0RF_0LE0RD_0RC1LE_1LA---_1LG1RB_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_0RE0LD_0LC1RE_1RA---_1RG1LB_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_12 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RA1LD_0LE---_1LB0LB_1RG1LB_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_0LA1RD_0RE---_1RB0RB_1LG1RB_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3817_13 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RD0RD_1LE0LB_1LA---_0RB1RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3817_14 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RD1RC_1RE---_1LA0LG_1LE0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_0LD1LC_1LE---_1RA0RG_1RE0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
