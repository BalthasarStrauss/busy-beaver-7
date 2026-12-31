(* SBC7_18698.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18698) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18698_00 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RA_0RB0RF_0LA0RD_0RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18698_01 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RA_0RB0RG_0LA0RD_0RC1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18698_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RA_0RB0RG_0LA0RD_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18698_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_0RB---_0LA0RA_1RG0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18698_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_0RB---_0LA0RG_1RG0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18698_05 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_0RB1RA_0LA0RA_1RG1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18698_06 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_0RB1RA_0LA0RG_1RG1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18698_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LA_1LB0RC_1LA0LD_1LA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RA_1RB0LC_1RA0RD_1RA0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18698_08 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LA_1LB0RC_1LA0LD_1LA1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RA_1RB0LC_1RA0RD_1RA1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18698_09 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LC_1LB0RC_1LA0LD_1LA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1RC_1RB0LC_1RA0RD_1RA0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18698_10 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LC_1LB0RC_1LA0LD_1LA1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1RC_1RB0LC_1RA0RD_1RA1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18698_11 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RA_0LE---_1LB0LF_1RE0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18698_12 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD1RF_1LE---_1LG1RA_0RE1LG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18698_13 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD1RA_1RE0LA_1LD0RB_0RC0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18698_14 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD1RA_1RE0LA_1LD0RB_1RE0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
