(* SBC7_14161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LE_1RE0RC_1LA1RB_1LB0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14161_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LE_1RE0RG_1LA1RB_1LB1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LG_1RE0RC_1LA1RB_1LB0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14161_03 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0RB_1LA1RF_---1RD_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14161_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1LE_1LB1RG_0LA0RA_1RD1RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_05 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1LG_1RE0LG_1LA1RB_1LB0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1LG_1RE0RC_1LA1RB_1LB0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_07 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1RG_1RE0RC_1LA1RB_1LB0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_08 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1RG_1RE0RC_1LA1RB_1LB0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14161_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1RG_1RE0RC_1LA1RB_1LB1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=00 d1=10 d1a=11 *)
Lemma sbc7_14161_10 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LB0LD_1RE---_0RF0LA_1LC0RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [1] [0] [0;0] [1;0] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14161_11 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LB1RD_1LE0RA_0RG1LF_0LD0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1RB1LD_1RE0LA_0LG1RF_0RD0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14161_12 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LB1RD_1LE0RA_0RG1LF_0LD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1RB1LD_1RE0LA_0LG1RF_0RD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14161_13 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LB1RD_1LE0RA_1RG1LF_0LD0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1RB1LD_1RE0LA_1LG1RF_0RD0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14161_14 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD0LA_0RD1RE_1LA0RB_1LC0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
