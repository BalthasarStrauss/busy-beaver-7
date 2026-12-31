(* SBC7_20249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20249_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RC1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LC1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20249_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RF1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LF1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20249_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA0LD_1LE0RB_0LF1LG_1RE0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RA0RD_1RE0LB_0RF1RG_1LE0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20249_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA1LD_0RE---_1RG0LF_0LG0RB_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20249_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LE0LD_0LC---_1LA0LG_1LG1LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RE0RD_0RC---_1RA0RG_1RG1RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20249_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0LB0LE_0RA0LF_0LG0RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20249_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0LB0LG_0RA0LF_1LC0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20249_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0LB0RG_0RA0LF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20249_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0LB1RB_0RA0LF_0RG0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20249_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0LB1RB_0RA0LF_1RG0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20249_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0LB1RG_0RA0LF_0RD0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20249_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0RE0LB_1LA0RG_1LC0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20249_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0RE0LB_1LA0RG_1LC0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20249_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LB1LC_1RG1LF_0RA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20249_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LB1LC_1RG1RD_0RA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.
