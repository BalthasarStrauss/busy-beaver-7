(* SBC7_15327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15327_00 : ~halts (TM_from_str "1RB1LB_0LC---_1RG0LD_0RE0LF_1LF1RC_0RA1RD_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15327_01 : ~halts (TM_from_str "1RB1LB_0LC---_1RG0LD_0RE0LF_1LF1RC_0RA1RD_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15327_02 : ~halts (TM_from_str "1RB1LB_0LC---_1RG0LD_0RE0LF_1LF1RC_0RA1RF_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15327_03 : ~halts (TM_from_str "1RB1LB_0LC---_1RG0LD_0RE0LF_1LF1RC_0RA1RG_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15327_04 : ~halts (TM_from_str "1RB1LB_0LC---_1RG1RD_1LE1RC_0RA0RF_0RG0LD_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15327_05 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LA1LD_0LE1LF_1RF1LD_0RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RA_1RA1RD_0RE1RF_1LF1RD_0LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15327_06 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LA1RD_0LE1LF_1RF1LD_0RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RA_1RA1LD_0RE1RF_1LF1RD_0LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15327_07 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE1LD_0RA0LD_0RF0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15327_08 : ~halts (TM_from_str "1RB1LB_0LC0LB_1LF1LD_1LE0RG_0RA0LE_1RD---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RB_1RF1RD_1RE0LG_0LA0RE_1LD---_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15327_09 : ~halts (TM_from_str "1RB1LB_0LC0LC_0LF0RD_1RE1LB_1LC0RA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_0RF0LD_1LE1RB_1RC0LA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15327_10 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LA1RD_0RE0RF_1RC0LC_1RD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15327_11 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LD0RD_1RE1LF_1LA0RA_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1RD0LD_1LE1RF_1RA0LA_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15327_12 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LD0RD_1RE1LF_1LA0RA_0LG---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1RD0LD_1LE1RF_1RA0LA_0RG---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15327_13 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RG0RD_0LE---_1LF1RC_0RA0LF_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15327_14 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RD_1RE1LA_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LD_1LE1RA_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
