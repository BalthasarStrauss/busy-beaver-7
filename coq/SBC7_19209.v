(* SBC7_19209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19209_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_1LB---_0LF0LG_1RB0LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LA_1RB---_0RF0RG_1LB0RB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_01 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_0RB0LB_0LF0RA_1RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19209_02 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_1LB0LB_0LD0LA_1RB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LF_1RB0RB_0RD0RA_1LB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_03 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD---_1LE1RD_1RF0LD_1RA0RF_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19209_04 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0LE_0LC1RA_1LC1RF_1LC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_05 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_0RE1LF_1LF0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19209_06 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1LE0RB_0RB1RF_0LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_07 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1RE1LF_1LE0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_19209_08 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LC1RD_0RA0LE_1LB1LF_0LD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_1RC1LD_0LA0RE_1RB1RF_0RD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_09 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0RE0RB_0LB1LF_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19209_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_1RD1LE_0LB0RB_0LA0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19209_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_1RE0RB_0LB1LD_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_12 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE1LD_1RB0LB_0RD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_13 : ~halts (TM_from_str "1RB0RG_0RC1LG_0LD1RF_1LE1LA_1RB0LE_1RD---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19209_14 : ~halts (TM_from_str "1RB0RG_0RC1LG_1RD---_1LE1RD_1RF0LD_1RA0RF_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
