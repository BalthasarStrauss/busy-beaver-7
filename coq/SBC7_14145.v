(* SBC7_14145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_14145_00 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE0RB_0RF0LG_1LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_14145_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE0RB_0RF0RC_1LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_14145_02 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE0RB_0RF1LE_1LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14145_03 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14145_04 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC1LE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC1RE_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14145_05 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RF0RD_0RE1LD_1LB1RA_0LD0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14145_06 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RF0RD_0RE1LD_1LB1RA_0LD0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14145_07 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RF1LD_0RE0LF_1RA1RC_0RE1LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14145_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RF1LD_1LE0RB_0LC1LG_0LB---_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LF1RD_1RE0LB_0RC1RG_0RB---_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14145_09 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0LB_1RE0LG_1LA1LG_1RD1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0RB_1LE0RG_1RA1RG_1LD1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14145_10 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0LE_1RE1LF_0RF1LA_1LC0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0RE_1LE1RF_0LF1RA_1RC0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14145_11 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0LE_1RE1LF_0RF1LA_1LC0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0RE_1LE1RF_0LF1RA_1RC0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14145_12 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RA_1LD1RE_1LA0RD_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LA_1RD1LE_1RA0LD_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14145_13 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LA_0LE1RF_0RG0LE_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14145_14 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LG_0RF0LE_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
