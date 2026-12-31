(* SBC7_17579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17579_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_1LE0LC_1LF0RB_0RE1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LG1RD_1RE0RC_1RF0LB_0LE1RA_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17579_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE1LA_0RD0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RE1RA_0LD0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17579_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0LE_1RA0LG_1RD0RA_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0RE_1LA0RG_1LD0LA_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17579_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE1LG_0RE1RB_0RD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE1RG_0LE1LB_0LD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17579_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LA1LD_0LE0RE_1LF0LC_0RB0LG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RA1RD_0RE0LE_1RF0RC_0LB0RG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A D [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17579_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LG0LD_0LE0RF_0LF1LG_0RB0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RG0RD_0RE0LF_0RF1RG_0LB0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17579_06 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE1RC_1LF0LG_0LC0RD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE1LC_1RF0RG_0RC0LD_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17579_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0LA1RE_0LF0RB_1LD0LC_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_0RA1LE_0RF0LB_1RD0RC_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17579_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LC_1RA0RF_0LC0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RC_1LA0LF_0RC0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17579_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_0LF1RE_0RC0LB_0RA1LC_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_0RF1LE_0LC0RB_0LA1RC_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17579_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LG_0LE0LE_0RG1LF_0LB1LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RG_0RE0RE_0LG1RF_0RB1RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17579_11 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0LE_1LE0RD_0LF0RA_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0RE_1RE0LD_0RF0LA_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17579_12 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LB_1LE0RG_0LF1RC_0RA1LD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RB_1RE0LG_0RF1LC_0LA1RD_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17579_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LG_1LE1RC_0LF1RC_0RA1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RG_1RE1LC_0RF1LC_0LA1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17579_14 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RE_1LE1RC_0LF1RC_0RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LE_1RE1LC_0RF1LC_0LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
