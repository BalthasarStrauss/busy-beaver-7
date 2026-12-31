(* SBC7_17209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17209_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_1RG1RA_1LC0RA_0RC0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17209_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD1LC_0RA1LE_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17209_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE0LD_1LE1RE_0RF0RF_0RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17209_03 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0RB0RG_1RA1LA_1RD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17209_04 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LG1LD_1LE0RE_0RA0LB_1RD0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17209_05 : ~halts (TM_from_str "1RB1RF_1LC1RF_0RA0LD_1LE---_1RA0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_0LA0RD_1RE---_1LA0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17209_06 : ~halts (TM_from_str "1RB1RF_1LC1RF_0RA0LD_1LE---_1RA0LG_0LG1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_0LA0RD_1RE---_1LA0RG_0RG1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17209_07 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RF0LD_1LE---_1RA0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LF_1LF0RD_1RE---_1LA0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17209_08 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1LE0LG_1RF1LF_0LD0RA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_---1RD_1RE0RG_1LF1RF_0RD0LA_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17209_09 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LE0RD_0RA0LB_1RD1RB_0RB---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17209_10 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LF0RD_0RB0LE_1LC---_1RD1RE_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17209_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LF0RD_0RB1RE_0LF---_1RD0LD_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17209_12 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RF1LD_1LE0LC_1RF1LF_0LD0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_0LF1RD_1RE0RC_1LF1RF_0RD0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17209_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LE1LD_1LE0LC_1RF1LF_0LD0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RE1RD_1RE0RC_1LF1RF_0RD0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17209_14 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_0LE---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
