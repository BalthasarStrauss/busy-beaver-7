(* SBC7_16483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16483_00 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RF0LD_0LE0RD_1LA---_1RE1LD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LC_1LF0RD_0RE0LD_1RA---_1LE1RD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16483_01 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RF0LD_0LE0RD_1LA---_1RE1LD_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LC_1LF0RD_0RE0LD_1RA---_1LE1RD_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16483_02 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1RD_0RE0LE_1LB0RF_1LA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1LD_0LE0RE_1RB0LF_1RA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16483_03 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_0RF1LG_1RB0LB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_0LF1RG_1LB0RB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16483_04 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_0RF1LG_1RB0LF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_0LF1RG_1LB0RF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16483_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_0RF1RG_1RB0LF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_0LF1LG_1LB0RF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16483_06 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1LF0RF_0RB0LF_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16483_07 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1LF0RF_0RB1LG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16483_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1RF1LG_0LF0RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_1LF1RG_0RF0LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16483_09 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LD_1RE---_1LF0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16483_10 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0RB_1RE---_1LF0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16483_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0RD_1RE---_1LF0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16483_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LB_1RE---_1LA0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16483_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LB_1RE---_1LA0RF_0RB0LE_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16483_14 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LB_1RE---_1LA0RF_0RB0LF_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
