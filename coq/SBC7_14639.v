(* SBC7_14639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14639_00 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14639_01 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14639_02 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RF0LD_1LE1RA_1LF1LB_1LG1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_0LF0RD_1RE1LA_1RF1RB_1RG1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14639_03 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LE1LA_1RC1LC_0LF0RA_0LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_1RE1RA_1LC1RC_0RF0LA_0RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14639_04 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LG0LD_1LE---_1LF0RF_1LA0RG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0RG0RD_1RE---_1RF0LF_1RA0LG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14639_05 : ~halts (TM_from_str "1RB0RC_1LA0RE_0RF0LD_1LE1RA_0RD1LF_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14639_06 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LA0RD_0RE1RF_1LF1RG_0LG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14639_07 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_0LB0LA_1RF---_1RB1RG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_1RD0RC_0RB0RA_1LF---_1LB1LG_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14639_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_0LE0LD_0LC---_0RB1LF_1LG0RG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_0RE0RD_0RC---_0LB1RF_1RG0LG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14639_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_0LE0RD_0LE0LG_0RB1LF_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_0RE0LD_0RE0RG_0LB1RF_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14639_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE---_1LA0LE_1RA1LG_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14639_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA1LG_1RA1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14639_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RD_1LA0RG_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14639_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_1RC0LE_1LA0LE_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14639_14 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_1RC0LE_1LA0LE_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
