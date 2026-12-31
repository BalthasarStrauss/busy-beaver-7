(* SBC7_18669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18669_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE1RG_1LC1RA_0RE1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_1RE1LG_1RB0RF_0RB1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18669_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RC_1RE---_1RF0RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18669_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RC_1RE---_1RF0RF_0RB1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18669_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RC_1RE---_1RF1LF_0RB1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RD_1RE0LC_1RC0RG_0RB0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_18669_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LC1LA_0RC1LE_0RF---_1LG0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RC1RA_0LC1RE_0LF---_1RG0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18669_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1RD_1RE---_1LA0RF_1RB0LG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18669_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LG1RD_1RE---_0LA0RF_0RA1RC_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18669_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LG1RD_1RE---_0LA0RF_0RA1RC_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD0LD_1RE---_1LA0RG_1LA0LE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD0LD_1RE---_1LA0RG_1LA0LE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD0LD_1RE---_1LA0RG_1LA0LF_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD0LD_1RE---_1LA0RG_1LA0LF_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18669_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD0LD_1RE---_1LF0RG_1LA0LF_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
