(* SBC7_14478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14478_00 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_0RC0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14478_01 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_0RC0LC_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_02 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_0RC0LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_03 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RG_0LA0RB_0LA0LF_0LB---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14478_04 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RG_0LA0RE_0RC0LF_1LD---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_05 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RG_0LA0RE_0RC0LF_1LD---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_06 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RG_0LA0RE_0RC0LF_1LD---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_07 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0LE_0LE0RD_1RF1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0RE_0RE0LD_1LF1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_08 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0LE_0LE1RF_1RG1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0RE_0RE1LF_1LG1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_14478_09 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0RA_0LE0LB_1RB0LB_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0LA_0RE0RB_1LB0RB_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14478_10 : ~halts (TM_from_str "1RB0RA_0RC1LG_0LD0RE_1RE0LB_1RF---_1LD0LA_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14478_11 : ~halts (TM_from_str "1RB0RA_0RC1LG_0RD0LA_1LE0RE_0LF0LD_1LG---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14478_12 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD0LE_0LE0RD_1RF1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD0RE_0RE0LD_1LF1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14478_13 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD1RG_0LE0LE_0LA0LF_1LE---_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD1LG_0RE0RE_0RA0RF_1RE---_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14478_14 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LB1LD_1LE0RC_1LF0LE_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RB1RD_1RE0LC_1RF0RE_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.
