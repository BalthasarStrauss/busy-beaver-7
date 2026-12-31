(* SBC7_13042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13042_00 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0LD_0LB1RE_0RF0LC_1LG0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0RD_0RB1LE_0LF0RC_1RG0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13042_01 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0LG_1LB1RE_0RF0LC_1LG0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0RG_1RB1LE_0LF0RC_1RG0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13042_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0LG_0LB1LA_0LC1RD_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0RG_0RB1RA_0RC1LD_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13042_03 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RB_1LA1LE_1LF0LC_1RC0LG_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LB_1RA1RE_1RF0RC_1LC0RG_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13042_04 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RD_0LB1RE_0RC0LD_0LG0LE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RG0RE_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13042_05 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1RE_1LE1RD_1RF0RC_0RA0LB_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13042_06 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LF0LE_0LD0RF_0RB0LB_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LF_1RF0RE_0RD0LF_0LB0RB_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13042_07 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RE_0RE0LD_1LF1RA_0LC1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13042_08 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0RG_1LC0LE_1LF0RA_0LG0LD_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13042_09 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1RB0LE_1LA0LF_0LC1LD_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13042_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RE_0LF0LC_1LD0RG_1LA0RE_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13042_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RE_0LG0LE_1LD0RF_1RE1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_13042_12 : ~halts (TM_from_str "1RB---_1RC1RC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13042_13 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RE_1LE0LB_1RG1LF_0LG0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LE_1RE0RB_1LG1RF_0RG0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=01110 d1a=011 *)
Lemma sbc7_13042_14 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RD_1LE0RB_0LF1RD_0LA0LG_0LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [0] [0] [1;0;0;1;0] [0;1;1;1;0] [0;0;1;1;1] [0;1;1] [1;0;0;1;0] 15000%N. Qed.
