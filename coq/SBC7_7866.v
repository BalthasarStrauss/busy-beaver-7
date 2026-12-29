(* SBC7_7866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7866_00 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_1LE---_0LB1LC_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0LD_1RE---_0RB1RC_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7866_01 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_1LE---_0LB1RB_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0LD_1RE---_0RB1LB_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7866_02 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LC_1RG---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7866_03 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_1LE1RB_1LB1LG_0RD1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1RD_1RE1LB_1RB1RG_0LD1LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7866_04 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_0RE1RG_0RB0LE_1RG---_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7866_05 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_1LE---_0LB0LB_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_1RE---_0RB0RB_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7866_06 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_1LE---_0LB1RB_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_1RE---_0RB1LB_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7866_07 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RD_1LE---_0LB0LB_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LD_1RE---_0RB0RB_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7866_08 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RD_1LE---_0LF0LC_1LC0RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LD_1RE---_0RF0RC_1RC0LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7866_09 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RD_1RE0RE_0RB0LF_1LG0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7866_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RD_1RE0RE_0RB0LF_1LG1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7866_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LD1RC_1RF0LE_1LB---_0RA0RG_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7866_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LE0LD_1LE---_1RB1LB_1RG1RB_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RE0RD_1RE---_1LB1RB_1LG1LB_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7866_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LE1RD_0RC0LE_0LF0RA_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7866_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0LA0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
