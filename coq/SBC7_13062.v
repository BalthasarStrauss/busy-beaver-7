(* SBC7_13062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13062_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13062_01 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RG_1RE1LF_0RF1RB_1LC1LA_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_0RD0LG_1LE1RF_0LF1LB_1RC1RA_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_13062_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RA1LD_1LE0LC_1RF1RE_0RG0LE_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13062_03 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13062_04 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13062_05 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RG_1LE1RF_0LF1RG_1RB0LC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13062_06 : ~halts (TM_from_str "1RB---_0LC---_0LF0RD_0RE0LG_1LC1RF_1RD1RE_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13062_07 : ~halts (TM_from_str "1RB---_0LC---_0LF1LD_1RE0LF_1LG1RC_0LG0RD_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RF1RD_1LE0RF_1RG1LC_0RG0LD_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10110 d1=01110 d1a=01 *)
Lemma sbc7_13062_08 : ~halts (TM_from_str "1RB---_0LC0LA_0LG1RD_1LE1LG_0LB0LF_1LD0LF_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RG1LD_1RE1RG_0RB0RF_1RD0RF_1LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;0;1;0] [0] [1;0;1;1;0] [0;1;1;1;0] [0;0;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_13062_09 : ~halts (TM_from_str "1RB---_0LC0LA_0LG1RD_1LE1LG_0LB0LF_1LD1LF_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RG1LD_1RE1RG_0RB0RF_1RD1RF_1LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13062_10 : ~halts (TM_from_str "1RB---_0LC0LA_1LE0RD_1RE1LF_0RF0RB_1LG0LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1RE0LD_1LE1RF_0LF0LB_1RG0RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13062_11 : ~halts (TM_from_str "1RB---_0LC0LD_0LF1LA_0LE0RE_1RF1LC_0RG0LD_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0RF1RA_0RE0LE_1LF1RC_0LG0RD_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13062_12 : ~halts (TM_from_str "1RB---_0LC0LD_1RF1LA_0RC0LE_0RB1LG_0RG1LD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LF1RA_0LC0RE_0LB1RG_0LG1RD_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13062_13 : ~halts (TM_from_str "1RB---_0LC0LD_1RG1LA_0RE0LE_0RF1LB_1LC0LD_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LG1RA_0LE0RE_0LF1RB_1RC0RD_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13062_14 : ~halts (TM_from_str "1RB---_0LC0LE_1LA1RD_1RE0LG_1RF0RD_0LG0RD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA1LD_1LE0RG_1LF0LD_0RG0LD_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
