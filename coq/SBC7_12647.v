(* SBC7_12647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12647_00 : ~halts (TM_from_str "1RB---_0LC1LE_0RE1LD_1LE0LF_1RF1LG_0RG0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0LE1RD_1RE0RF_1LF1RG_0LG0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_01 : ~halts (TM_from_str "1RB---_0LC1LF_0LD0RD_1RE1LG_0RF0LC_1LC0LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0RD0LD_1LE1RG_0LF0RC_1RC0RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12647_02 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0LD_1RA1LC_0RF1RG_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_03 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD1LA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD1RA_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_04 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_05 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1RC_1RC1LB_1LD0RD_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1LC_1LC1RB_1RD0LD_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12647_06 : ~halts (TM_from_str "1RB---_0LC1LG_1LB0LD_1RE0LA_0RF1RG_0RB0RE_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_07 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LB_1LB0RB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RB_1RB0LB_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_08 : ~halts (TM_from_str "1RB---_0LC1LG_1RG1LD_0LE1LA_0RF0LB_1LB0RB_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LG1RD_0RE1RA_0LF0RB_1RB0LB_0LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12647_09 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1RG_1LB1RF_0RG0LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12647_10 : ~halts (TM_from_str "1RB---_0LC1RB_1LA1LD_0LE0RG_0RF0LG_1LB1LA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RA1RD_0RE0LG_0LF0RG_1RB1RA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12647_11 : ~halts (TM_from_str "1RB---_0LC1RB_1LA1LD_0LE0RG_0RF0LG_1LG1LA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RA1RD_0RE0LG_0LF0RG_1RG1RA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=01110 d1a=011 *)
Lemma sbc7_12647_12 : ~halts (TM_from_str "1RB---_0LC1RC_0RD0RD_1LE0RG_0LF1RD_1LA0LB_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [0] [0] [1;0;0;1;0] [0;1;1;1;0] [0;0;1;1;1] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12647_13 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12647_14 : ~halts (TM_from_str "1RB---_0LC1RD_1LB1LD_1RE0LF_1LG1RC_0LG0RD_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RB1RD_1LE0RF_1RG1LC_0RG0LD_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
