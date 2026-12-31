(* SBC7_19099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19099_00 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_0LE0LB_1RD0RF_1RG1LD_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_0RE0RB_1LD0LF_1LG1RD_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19099_01 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_0LE0LB_1RD0RF_1RG1LD_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_0RE0RB_1LD0LF_1LG1RD_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19099_02 : ~halts (TM_from_str "1RB0RF_1LC---_0RA0LD_1RE1LG_1RF0RE_0LA0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19099_03 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1RD_1RA0LE_1LD1LE_1RG1RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19099_04 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RG_1LF0RC_1RA1LC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F E D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19099_05 : ~halts (TM_from_str "1RB0RF_1LC---_0RE0LD_0RE1LA_1LF1RG_0LG0RD_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19099_06 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE0LC_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE0RC_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19099_07 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE0LC_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE0RC_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19099_08 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19099_09 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE0LF_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE0RF_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19099_10 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE1RA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE1LA_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19099_11 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE1RA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE1LA_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19099_12 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19099_13 : ~halts (TM_from_str "1RB0RF_1LC---_0RG1RD_1LE1LD_1RA0LG_0RE0LF_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LG1LD_1RE1RD_1LA0RG_0LE0RF_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19099_14 : ~halts (TM_from_str "1RB0RF_1LC---_0RG1RD_1LE1LD_1RA0LG_0RE1RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LG1LD_1RE1RD_1LA0RG_0LE1LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
