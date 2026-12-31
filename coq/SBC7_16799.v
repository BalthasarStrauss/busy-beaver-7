(* SBC7_16799.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16799) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16799_00 : ~halts (TM_from_str "1RB1RC_1RC1RF_0RD0LC_1LE1RG_0LB0RC_1LA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16799_01 : ~halts (TM_from_str "1RB1RC_1RC1RF_0RD0LC_1LE1RG_0LB0RC_1LA---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16799_02 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0LF_0LA1LE_0RE0LC_---0RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16799_03 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0LF_0LA1LE_0RE0LC_---0RG_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16799_04 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0RE_1LA1LC_0RF0LC_1LG1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16799_05 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1LF_0LA1LE_0RE0LC_---0RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16799_06 : ~halts (TM_from_str "1RB1RC_1RC1RG_0LD1RE_0LA1LD_0RA0RF_0LE0RC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16799_07 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LG_0LA0LE_1LD1LF_0RA0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16799_08 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RE_0LE---_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16799_09 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RE_0LE0RB_0RF0LA_1LA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_16799_10 : ~halts (TM_from_str "1RB1RD_0LB0RC_1RD0LE_1LE0RA_0LG0LF_1LC---_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0LC_1LD0RE_1RE0LA_0RG0RF_1RC---_1RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16799_11 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD1LC_1RE0LE_0RA0LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16799_12 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD1LF_0RE0RG_1RA0RC_0RF0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16799_13 : ~halts (TM_from_str "1RB1RD_0LB1LC_1LD0LG_1RE0RB_1RB1RF_0RD0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16799_14 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RD0LA_1LC1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
