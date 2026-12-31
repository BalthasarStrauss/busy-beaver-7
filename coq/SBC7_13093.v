(* SBC7_13093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13093_00 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1RC_1RB0LB_1LD1LF_1RE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1LC_1LB0RB_1RD1RF_1LE0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13093_01 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_0RD1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_0LD1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13093_02 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LA1LE_0LF0RE_1RA0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RA1RE_0RF0LE_1LA0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13093_03 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1RE1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1LE1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13093_04 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_1RE1RD_0RG1RF_1LF0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13093_05 : ~halts (TM_from_str "1RB---_1LC1LE_1RE0LD_0LE0LG_1LB0RF_0RC1RD_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1LE0RD_0RE0RG_1RB0LF_0LC1LD_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13093_06 : ~halts (TM_from_str "1RB---_1LC1LE_1RE1RD_1LF0LB_0LD0RF_1LG0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1LE1LD_1RF0RB_0RD0LF_1RG0LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13093_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0RC_1RE1LG_0RF0LC_1LC0LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0LC_1LE1RG_0LF0RC_1RC0RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13093_08 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0RD_1RE1RE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0LD_1LE1LE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13093_09 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RB1LE_0RB0LC_0LG1RF_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RE0RD_0LB1RE_0LB0RC_0RG1LF_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13093_10 : ~halts (TM_from_str "1RB---_1LC1LF_1RA1RD_0LB1LE_0RF0RD_1LG1RE_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LA1LD_0RB1RE_0LF0LD_1RG1LE_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13093_11 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_0RB0LE_0LG1RA_0LD0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_0LB0RE_0RG1LA_0RD0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13093_12 : ~halts (TM_from_str "1RB---_1LC1LF_1RF0LD_0RE1RA_0LC0RF_0RG0LF_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13093_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0LD_0RB1RB_0LF0LB_1LA1RD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0RD_0LB1LB_0RF0RB_1RA1LD_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13093_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0RF0LB_1RD1RB_1LC1RG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
