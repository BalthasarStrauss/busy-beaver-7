(* SBC7_14843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_00 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LG_0LA1RE_0LF0LB_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RG_0RA1LE_0RF0RB_1RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LG_0LA1RE_0LF0LB_1LC0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RG_0RA1LE_0RF0RB_1RC0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LG_0LA1RE_0LF0LB_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RG_0RA1LE_0RF0RB_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LG_0LE---_1RB1LF_0LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RG_0RE---_1LB1RF_0RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_0RB0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_0RB1LG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14843_08 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_0RB1RG_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_09 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_0RG0LC_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_1LG0LC_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_11 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC0RB_1RG0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_12 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC0RC_1RG0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_13 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC0RG_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14843_14 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_1LF---_0RG1LF_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
