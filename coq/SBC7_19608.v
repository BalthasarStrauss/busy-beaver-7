(* SBC7_19608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19608_00 : ~halts (TM_from_str "1RB1LD_1RC---_0LC0RD_1LE0RF_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RC0LD_1RE0LF_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19608_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LC0RD_1LE0RF_0LF0LE_0LA0LG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RC0LD_1RE0LF_0RF0RE_0RA0RG_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19608_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LC0RD_1LE0RF_0LF0LE_0LA0LG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RC0LD_1RE0LF_0RF0RE_0RA0RG_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19608_03 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1LG_1LE0LA_1RF1RE_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19608_04 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1RF_1LE0LA_0RF0LF_1RG1RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19608_05 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LC_1LE0RF_0LF0LC_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RC_1RE0LF_0RF0RC_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19608_06 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LE0RF_0LA1RG_0LB1LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RE0LF_0RA1LG_0RB1RF_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19608_07 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LE0RF_0LA1RG_1LB1LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RE0LF_0RA1LG_1RB1RF_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19608_08 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RE_0LE0RG_1LF0LF_0LA1RC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LE_0RE0LG_1RF0RF_0RA1LC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19608_09 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1LF_0LA0LE_0RD0RF_0LG1RE_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RA1RF_0RA0RE_0LD0LF_0RG1LE_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E D [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19608_10 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_0LF1LE_1RE0LA_1LG0RG_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_0RF1RE_1LE0RA_1RG0LG_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19608_11 : ~halts (TM_from_str "1RB1LD_1RC---_1LC0RA_0LE0LG_0LG0LF_1LD0RE_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RC0LA_0RE0RG_0RG0RF_1RD0LE_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19608_12 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0RD_0RF0LE_1LG0LC_0LA0RB_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19608_13 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LA0LE_0RG0LF_0RC1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_19608_14 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LE0LA_1RF1LG_0RC0RB_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
