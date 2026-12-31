(* SBC7_14344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14344_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0LF_1RE0RC_1LB1RB_0LA---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14344_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0LF_1RE0RC_1LB1RB_1LA---_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14344_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0LF_1RE0RG_1LB1RB_0LA---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14344_03 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0RB_1LD1LE_0RF---_0LA1LF_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD0LB_1RD1RE_0LF---_0RA1RF_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14344_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0LA_0RD1RE_1LF0RB_---0LG_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14344_05 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14344_06 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14344_07 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14344_08 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14344_09 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD1RG_1LB---_1LF0LD_1RG0RA_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD1LG_1RB---_1RF0RD_1LG0LA_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14344_10 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LB0RE_0RF0LA_1LA0RC_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14344_11 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LB0RG_0LF0LB_1RB0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14344_12 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LB0RG_0LF0LE_1RB0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14344_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LE0RG_0LF0LE_1RB0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14344_14 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LA_1RE1LE_0LF0RB_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
