(* SBC7_19864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19864_00 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19864_01 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19864_02 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19864_03 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LG_0LE0RD_1RB1LA_1LC1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RG_0RE0LD_1LB1RA_1RC1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19864_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_0LD0RF_1RE0LG_1LE0LA_1LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RB_0RD0LF_1LE0RG_1RE0RA_1RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19864_05 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD0RG_1RE1RF_0LA---_1LC1RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19864_06 : ~halts (TM_from_str "1RB1LF_0RC1LC_0LD0RF_1RE0LG_1LE0LA_1LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_0RD0LF_1LE0RG_1RE0RA_1RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19864_07 : ~halts (TM_from_str "1RB1LF_0RC1LC_0LD0RF_1RE0LG_1LE0LA_1LG1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_0RD0LF_1LE0RG_1RE0RA_1RG1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19864_08 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19864_09 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19864_10 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1RG_1LE0RE_0LF0LD_0LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19864_11 : ~halts (TM_from_str "1RB1LF_0RC1LD_0LD1RA_0RE0LE_1LF1RG_0LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19864_12 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA0LD_0RF0RE_1RD1LE_0LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA0RD_0LF0LE_1LD1RE_0RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19864_13 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA0RF_0RE1RD_1LC---_0LA0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA0LF_0LE1LD_1RC---_0RA0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19864_14 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA0RF_0RE1RD_1LC---_0LA0LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA0LF_0LE1LD_1RC---_0RA0RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
