(* SBC7_13184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1LD_0LE1LA_1LB0LB_1RG1LB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LA1RD_0RE1RA_1RB0RB_1LG1RB_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LG0LD_0LE0RE_1LA1LB_1LD0RE_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RG0RD_0RE0LE_1RA1RB_1RD0LE_1LD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13184_02 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE1LB_1LB1RF_1RA0LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13184_03 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_1RE0LC_0RB0RA_1LD0RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF0LD_1LE0RC_0LB0LA_1RD0LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LF1RD_0RE1RC_1LC1RD_1RA1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF1LD_0LE1LC_1RC1LD_1LA1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13184_05 : ~halts (TM_from_str "1RB---_0LC0RG_0LG0RD_1LE1RA_0LF1RE_0RC0LD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13184_06 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0LB_1LE0LE_1RF1LA_1LC1LE_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0RB_1RE0RE_1LF1RA_1RC1RE_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13184_07 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RC1LG_0LF0LE_1LD1LC_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE1LD_0LC1RG_0RF0RE_1RD1RC_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_08 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LC_0RE1RF_0LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_09 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_10 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_11 : ~halts (TM_from_str "1RB---_0LC1LC_0LG0RD_1LE0RE_0LF1LA_1RG1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RG0LD_1RE0LE_0RF1RA_1LG1RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_12 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1RD_1LB0RF_0RA1LD_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13184_13 : ~halts (TM_from_str "1RB---_0LC1LE_0RD0LB_1LE0RG_0LF0RE_1RC1LG_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0LD0RB_1RE0LG_0RF0LE_1LC1RG_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13184_14 : ~halts (TM_from_str "1RB---_0LC1LF_1RD1LB_0RE0LA_1LG1RF_0RG1RD_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
