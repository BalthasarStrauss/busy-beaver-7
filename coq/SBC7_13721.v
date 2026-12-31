(* SBC7_13721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13721_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RC---_1LC0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13721_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1LE---_1LB0LG_0RG0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0RD_1RE---_1RB0RG_0LG0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13721_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1LE0LA_1LB1LG_1RB0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0RD_1RE0RA_1RB1RG_1LB0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13721_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1RE1LB_1LF---_1LC0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13721_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_0LC1LE_1LB0RA_1RG1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0LD_0RC1RE_1RB0LA_1LG1RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13721_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_0LF1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_0RF1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13721_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_0LG1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_0RG1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_13721_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_1RC1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_1LC1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13721_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_0LF1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_0RF1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13721_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_0LF1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_0RF1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13721_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_0LF1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_0RF1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13721_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_0LG1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_0RG1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13721_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_0LG1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_0RG1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_13721_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_1RC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_1LC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13721_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_0LG1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_0RG1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
