(* SBC7_17633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17633_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RB0LE_1RG0RF_1RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LB0RE_1LG0LF_1LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17633_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0RD_1LD1LA_1RC1LG_1LE0LF_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF0LD_1RD1RA_1LC1RG_1RE0RF_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17633_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1RD_1LB0LC_0RD0RF_0LD1LA_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RG1LD_1RB0RC_0LD0LF_0RD1RA_1LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17633_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LB_0LB0LE_0RA1LF_0LG0LF_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RB_0RB0RE_0LA1RF_0RG0RF_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LG0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17633_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LA1LD_1LE1LG_0RB1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RA1RD_1RE1RG_0LB1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LD_1LE1LB_1LA0LG_1RB1RA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RD_1RE1RB_1RA0RG_1LB1LA_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE1LG_0LD0LF_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1LE1RG_0RD0RF_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17633_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LB0LG_0LE1RB_0RG1RA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RB0RG_0RE1LB_0LG1LA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_09 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LE0RG_1RB0LF_0LC1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RE0LG_1LB0RF_0RC1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LE1LA_0RD0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RE1RA_0LD0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LE1LA_0RD0LG_1RB1RF_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RE1RA_0LD0RG_1LB1LF_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17633_12 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_0LE0LG_0LC0LB_1RA1LD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF0RD_0RE0RG_0RC0RB_1LA1RD_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17633_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RG0LD_1RE1LG_0RB0LF_0LD0RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LG0RD_1LE1RG_0LB0RF_0RD0LC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17633_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE0LG_0LB0LD_1RB1LF_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE0RG_0RB0RD_1LB1RF_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
