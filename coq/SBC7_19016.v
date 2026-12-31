(* SBC7_19016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19016_00 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD0RA_1RA---_1LF0LG_1LA1LC_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat F B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19016_01 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD0RG_0LE---_1LB1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19016_02 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1LE0LE_1RG1LF_0LA0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1RE0RE_1LG1RF_0RA0RD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19016_03 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1LE0LE_1RG1LF_0LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1RE0RE_1LG1RF_0RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19016_04 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1LE0LG_1RB1LF_0LA0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1RE0RG_1LB1RF_0RA0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19016_05 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RA_0LA1RF_0LF---_0LG0RA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19016_06 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD0RA_1LE1RG_1LF0LD_1LA1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat F B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19016_07 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD1LG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19016_08 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD1RG_1RE0LE_0RF1LC_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19016_09 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD1RB_0LE0RA_1LA1LF_0LG---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD1LB_0RE0LA_1RA1RF_0RG---_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19016_10 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RA_0LA---_0LF0RG_0LG1LA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19016_11 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_0LB1RD_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19016_12 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19016_13 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_0LE1LD_1RA1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19016_14 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
