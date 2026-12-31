(* SBC7_12718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12718_00 : ~halts (TM_from_str "1RB---_1LB0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12718_01 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LG_1RE1RB_0RF0LE_1RB0RA_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12718_02 : ~halts (TM_from_str "1RB---_1LB0LC_0RD1LD_0LE0RF_1RF0LF_0RG0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12718_03 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LF_0RE0RG_0LA1RC_1RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12718_04 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC0LF_0RG1RA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12718_05 : ~halts (TM_from_str "1RB---_1LB0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12718_06 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LA_1RE1RF_0LF0RA_1LG1LC_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12718_07 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LA_1RE1RF_0LF0RA_1LG1RF_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12718_08 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LD_0LE0RA_1LF1RG_1RG0LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12718_09 : ~halts (TM_from_str "1RB---_1LB0RC_1LE0RD_1LA0RG_0LF0LG_0RD1LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RE0LD_1RA0LG_0RF0RG_0LD1RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12718_10 : ~halts (TM_from_str "1RB---_1LB1LC_0RD1RD_0RG0LE_1LF1RC_1RG1LC_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12718_11 : ~halts (TM_from_str "1RB---_1LB1LC_0RD1RE_0RG0LE_1LF0RD_1RG1LC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12718_12 : ~halts (TM_from_str "1RB---_1LB1LC_1RB0LD_1LE0RE_1RF0LG_0LF1RC_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LB0RD_1RE0LE_1LF0RG_0RF1LC_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12718_13 : ~halts (TM_from_str "1RB---_1LB1LC_1RB0LD_1LE0RE_1RF0LG_1RB1RC_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LB0RD_1RE0LE_1LF0RG_1LB1LC_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12718_14 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_0LB0RE_0RB0RC_1LG0LA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_0RB0LE_0LB0LC_1RG0RA_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
