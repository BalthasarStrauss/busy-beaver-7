(* SBC7_14477.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14477) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_14477_00 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_1RF0LE_0LA1LE_1RG0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_1LF0RE_0RA1RE_1LG0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14477_01 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14477_02 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14477_03 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14477_04 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LA0LE_0LB---_0RG1RB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14477_05 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE0RA_0LF0RD_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14477_06 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LA_0LF0RD_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14477_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RG_0LE0LE_0LA0LF_1LE---_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RD1LG_0RE0RE_0RA0RF_1RE---_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14477_08 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RG_0LE0LG_0LA0LF_1LE---_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RD1LG_0RE0RG_0RA0RF_1RE---_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14477_09 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RB_0RE0LC_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14477_10 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_---0LC_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14477_11 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_---0LC_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14477_12 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_0RC0LC_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14477_13 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_0RC0LC_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14477_14 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RE_0RC0LC_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
