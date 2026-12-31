(* SBC7_12947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12947_00 : ~halts (TM_from_str "1RB---_0LC1LD_1LG1RD_1RE0LF_0RF0RC_1LC0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RG1LD_1LE0RF_0LF0LC_1RC0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C G [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_01 : ~halts (TM_from_str "1RB---_0LC1LE_1RE1LD_0LE1LG_0RF0LB_1LG0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LE1RD_0RE1RG_0LF0RB_1RG0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=101 *)
Lemma sbc7_12947_02 : ~halts (TM_from_str "1RB---_0LC1LF_0RF0LD_0LE1LD_1RA1LD_0RG0RB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12947_03 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RB_1LF1RG_0RG0LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12947_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RD_1LF1RG_0RG0LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_05 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE---_1RC1LB_1LG1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE---_1LC1RB_1RG1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_06 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1LA_1RC1LB_1LD0RD_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1RA_1LC1RB_1RD0LD_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_07 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1LA_1RC1LB_1LD0RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1RA_1LC1RB_1RD0LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_08 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LG_1LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RG_1RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_09 : ~halts (TM_from_str "1RB---_0LC1LG_1RG1LD_0LE1LA_0RF0LB_1LB0RB_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LG1RD_0RE1RA_0LF0RB_1RB0LB_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_10 : ~halts (TM_from_str "1RB---_0LC1RA_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12947_11 : ~halts (TM_from_str "1RB---_0LC1RB_0LD0RC_1LE0LA_1RF1LC_1LD0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0RD0LC_1RE0RA_1LF1RC_1RD0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12947_12 : ~halts (TM_from_str "1RB---_0LC1RC_1RG1RD_1LE0RG_1LF0LD_1LA1RE_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12947_13 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LC_1RA1RE_0LC1RF_0RD0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12947_14 : ~halts (TM_from_str "1RB---_0LC1RD_0RF0LD_0LE1LA_1RC1LG_1LD0RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_0LF0RD_0RE1RA_1LC1RG_1RD0LD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
