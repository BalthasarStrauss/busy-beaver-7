(* SBC7_12898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_00 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1RE0LC_0RF0RA_0RG0LC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_01 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LD_0LE0RA_1LF1RG_1RD0LE_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_02 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LD_0LE0RA_1LF1RG_1RD0LE_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_03 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LD_0LE0RA_1LF1RG_1RD0RC_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12898_04 : ~halts (TM_from_str "1RB---_1LB0RC_0RE0LD_1RE0LG_1LF0RA_0RF0LG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_05 : ~halts (TM_from_str "1RB---_1LB0RC_1LG1LD_0RE1LC_1LA0LF_0RD0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RG1RD_0LE1RC_1RA0RF_0LD0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_12898_06 : ~halts (TM_from_str "1RB---_1LB0RC_1LG1RD_1RE0RA_1LF0LB_0LA0LG_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RG1LD_1LE0LA_1RF0RB_0RA0RG_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [1] [0] [0] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_12898_07 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1LD_0LC0LF_1RB0RD_0RC0LG_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_08 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RC_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0RD0LC_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12898_09 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0RF_1LE0RE_1RC0LG_0RA1LE_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1RD0LF_1RE0LE_1LC0RG_0LA1RE_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_12898_10 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_0LB0RE_0RB0RC_1LG0LA_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_0RB0LE_0LB0LC_1RG0RA_0LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_12898_11 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0RE_0LF0LE_1LG0RF_1RC0RA_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C F [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_12 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1RE_0RA0RC_0RF0LE_0LA0RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12898_13 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RF_1LG0LD_1LE0RC_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12898_14 : ~halts (TM_from_str "1RB---_1LC---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
