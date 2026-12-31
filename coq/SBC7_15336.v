(* SBC7_15336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15336_00 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_15336_01 : ~halts (TM_from_str "1RB1LB_0LC1LB_1LF1LD_1RC1RE_0LC0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RB_1RF1RD_1LC1LE_0RC0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_15336_02 : ~halts (TM_from_str "1RB1LB_0LC1LB_1LF1LD_1RE0LF_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RB_1RF1RD_1LE0RF_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_15336_03 : ~halts (TM_from_str "1RB1LB_0LC1LB_1LF1LD_1RE1RE_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RB_1RF1RD_1LE1LE_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15336_04 : ~halts (TM_from_str "1RB1LB_0LC1LD_0LA1RD_0RE0RD_1RF0LC_1LE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15336_05 : ~halts (TM_from_str "1RB1LB_0LC1LD_0LF0RD_1RE0RA_1LF1RB_0RD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0RF0LD_1LE0LA_1RF1LB_0LD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15336_06 : ~halts (TM_from_str "1RB1LB_0LC1LD_0LF0RD_1RE0RB_1LE0RA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0RF0LD_1LE0LB_1RE0LA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15336_07 : ~halts (TM_from_str "1RB1LB_0LC1LD_0LF0RD_1RE0RB_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0RF0LD_1LE0LB_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15336_08 : ~halts (TM_from_str "1RB1LB_0LC1LD_0LF0RD_1RE1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0RF0LD_1LE1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_15336_09 : ~halts (TM_from_str "1RB1LB_0LC1LD_1LF0LD_0RE0LB_0RF---_1RG0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1RF0RD_0LE0RB_0LF---_1LG0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1;0;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15336_10 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15336_11 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15336_12 : ~halts (TM_from_str "1RB1LB_0LC1LE_0LD0RC_0RE0LG_1RF0RA_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RE_0RD0LC_0LE0RG_1LF0LA_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15336_13 : ~halts (TM_from_str "1RB1LB_0LC1LE_0RF0LD_0LE0RE_1RC1RG_1LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RE_0LF0RD_0RE0LE_1LC1LG_1RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15336_14 : ~halts (TM_from_str "1RB1LB_0LC1LE_0RF0RD_1RE1LE_1LC0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RE_0LF0LD_1LE1RE_1RC0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.
