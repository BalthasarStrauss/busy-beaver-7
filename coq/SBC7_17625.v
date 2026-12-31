(* SBC7_17625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17625_00 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RG_0RA1LE_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LG_0LA1RE_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17625_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LB0RD_1LE0LA_0RF0LD_0RG1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB0LD_1RE0RA_0LF0RD_0LG1RA_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17625_02 : ~halts (TM_from_str "1RB---_0LC0RF_0LA1LD_1LE0RC_1RB0LG_1LG0RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RA1RD_1RE0LC_1LB0RG_1RG0LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17625_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_1RE0LC_1RF0RA_1LC0LA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_1LE0RC_1LF0LA_1RC0RA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17625_04 : ~halts (TM_from_str "1RB---_0LC1LE_0RE1LD_0LE1LF_1RF0LG_1LB0RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0LE1RD_0RE1RF_1LF0RG_1RB0LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17625_05 : ~halts (TM_from_str "1RB---_0LC1LF_1LB1RD_0RE1LF_1RC0LD_0LD1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RB1LD_0LE1RF_1LC0RD_0RD1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17625_06 : ~halts (TM_from_str "1RB---_0LC1LF_1LD0RD_1RE0LG_1LE1RB_0RD0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RD0LD_1LE0RG_1RE1LB_0LD0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17625_07 : ~halts (TM_from_str "1RB---_0LC1LG_1RA0LD_1LE1LF_1RC1LB_1RG0RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LA0RD_1RE1RF_1LC1RB_1LG0LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17625_08 : ~halts (TM_from_str "1RB---_0LC1RE_0RG1LD_0LE0RF_1RA1LC_1LB0RF_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_0LG1RD_0RE0LF_1LA1RC_1RB0LF_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17625_09 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1LD_1RE0RG_0RC0RD_1LD0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1RF1RD_1LE0LG_0LC0LD_1RD0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17625_10 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1LB0RB_0RB0LG_0RD1RD_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RE1RD_1RB0LB_0LB0RG_0LD1LD_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17625_11 : ~halts (TM_from_str "1RB---_0LC1RF_1LF1LD_1RE0RG_0RC0RD_1LD1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RF1RD_1LE0LG_0LC0LD_1RD1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17625_12 : ~halts (TM_from_str "1RB---_0LC1RG_0RA1LD_1LE0LE_0LF0RB_1RD0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0LA1RD_1RE0RE_0RF0LB_1LD0RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17625_13 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_1LB1RE_0RD1LF_0LA0RD_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_1RB1LE_0LD1RF_0RA0LD_0RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17625_14 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0RA_0LA1LF_1LB0LA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0LA_0RA1RF_1RB0RA_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
