(* SBC7_12733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12733_00 : ~halts (TM_from_str "1RB---_1LC1LF_1RB0RD_0LB1RE_0RF0RD_1LG0LA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LB0LD_0RB1LE_0LF0LD_1RG0RA_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_12733_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RC0LD_1LE0LC_0LF0LA_1RA0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LC0RD_1RE0RC_0RF0RA_1LA0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [0;1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12733_02 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1LG1LE_0LF1RE_0RD0RC_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1RG1RE_0RF1LE_0LD0LC_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12733_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RA0LE_0LG0RF_0LD0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LA0RE_0RG0LF_0RD0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12733_04 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LC0LF_0LB1RA_0RE1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_05 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_06 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_07 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_08 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12733_09 : ~halts (TM_from_str "1RB---_1LC1LG_0RB0LD_0LE1RD_1RA1LF_0LC1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LB0RD_0RE1LD_1LA1RF_0RC1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12733_10 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LF0RE_1RD1LE_1LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_1RF0LE_1LD1RE_1RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0RB0LC_0RD1LF_0LG0LA_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_0LB0RC_0LD1RF_0RG0RA_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_0RB1LE_0RD0LC_0RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_0LB1RE_0LD0RC_0LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12733_13 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_0RB1LE_1LB0LC_1RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_0LB1RE_1RB0RC_1LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12733_14 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_1RA1RE_1LD1RF_0RC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
