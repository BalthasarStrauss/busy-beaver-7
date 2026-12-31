(* SBC7_12674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12674_00 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12674_01 : ~halts (TM_from_str "1RB---_1LC1LG_0LG0LD_0LE1RF_1RA0LF_0LB1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RG0RD_0RE1LF_1LA0RF_0RB1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12674_02 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_1LE1RG_1RF0LD_1LG0RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12674_03 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_0RD0RF_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12674_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1RE1RC_1LF0LF_1LA1LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LB0RD_1LE1LC_1RF0RF_1RA1RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12674_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_0RB1LE_0RD0LC_1RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_0LB1RE_0LD0RC_1LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12674_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_1RA1RE_1RF1RF_0RC0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12674_07 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_1LE0LD_0LC1RB_1RG0LG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_1RE0RD_0RC1LB_1LG0RG_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12674_08 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1RA1LG_0RF0LB_0RD0RC_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12674_09 : ~halts (TM_from_str "1RB---_1LC1RC_1RG0RD_1RF1LE_0LF0LD_1LD0RA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_1LG0LD_1LF1RE_0RF0RD_1RD0LA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12674_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LD_0RE1LE_0LF0RG_1RG0LA_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12674_11 : ~halts (TM_from_str "1RB---_1LC1RD_0LD1LA_0RF0LE_0RB1RC_0LG0RE_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12674_12 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LA_0RB0LE_0LF0RF_1RD1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RA_0LB0RE_0RF0LF_1LD1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12674_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RB0RD_0RF0RA_0RG0LG_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_12674_14 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1RD_1RG0LB_1LD0RD_0LG1RF_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.
