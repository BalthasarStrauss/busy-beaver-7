(* SBC7_14913.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14913) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_14913_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_0LF1RA_1RG1LD_0LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_0RF1LA_1LG1RD_0RB0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_14913_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_0LG1RA_1RF1LF_0LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_0RG1LA_1LF1RF_0RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14913_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LF_0RD0LE_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RF_0LD0RE_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_0RE1RF_1LF1RG_0LG---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0RB_0RE1RF_1LF1RG_0LG---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0RD_0RE0LE_1LB1RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0RD_0RE0LE_1LB1RF_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0RD_0RE0LE_1LB1RF_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_0RE0LE_1LG1RF_0RB1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_0RE1RG_1LG1RF_0RB0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RB_0RE1RF_1LF1RG_0LG---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14913_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
