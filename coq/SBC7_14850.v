(* SBC7_14850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14850_00 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RA_0LE1RB_1RF1LA_0LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0LA_0RE1LB_1LF1RA_0RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14850_01 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RD_1RE1RA_1RA1LB_1RG1LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RG_1RA0LB_0LF1RB_1RC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RG_1RA0LB_0LF1RB_1RC0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RG_1RA1RB_1LC1RB_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_05 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RG_1RA1RF_1LC1RB_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14850_06 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RG_1RE1RE_1RA1LB_1RD1LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_07 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1LA_0LA0RG_0LF---_1LC0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1RA_0RA0LG_0RF---_1RC0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14850_08 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1LA_0LA1RE_0LF0LG_1LC0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1RA_0RA1LE_0RF0RG_1RC0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14850_09 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1LA_0LA1RG_0LF---_1LC0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1RA_0RA1LG_0RF---_1RC0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_10 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1LA_0LA1RG_0LF---_1LC0RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1RA_0RA1LG_0RF---_1RC0LA_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_11 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1LA_0LA1RG_0LF0LD_1LC0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1RA_0RA1LG_0RF0RD_1RC0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_12 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RA_0LA0LG_0LC---_0RB0RF_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_13 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RA_0LA0RB_0LC---_0RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14850_14 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RA_0LA0RB_0LC---_1LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
