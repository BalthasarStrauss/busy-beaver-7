(* SBC7_20154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_00 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RF0LF_0RC0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_01 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RF0LF_0RC0LF_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_02 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RF_0LE---_1RB0LB_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_03 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_04 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RF_0LE0RG_1RB0LB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_05 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_06 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20154_07 : ~halts (TM_from_str "1RB1RD_0RC1LE_0LD1RF_1LB0RA_0LF0LG_1LA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_0RD1LF_1RB0LA_0RF0RG_1RA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20154_08 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD0RA_0LE1RF_1RE1LC_0RG0RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [1] [1] [1;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20154_09 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RB_0RB0LE_0LF0RE_1LG1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_1RD1LB_0LB0RE_0RF0LE_1RG1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_10 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD1RF_1LD0LB_0LA0RB_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20154_11 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_0RE---_1LF0RB_0LG0LA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20154_12 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RE_0LE0RG_0RF1LA_1LA0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20154_13 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_0RF0LB_0LA0RG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_20154_14 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_1LB0LF_1RE0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
