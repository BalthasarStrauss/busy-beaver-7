(* SBC7_18928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB1RG_0RE0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB1RG_0RE1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18928_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RB_0LB---_0LG0RA_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RB_0LB0RA_0LG---_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RB_0LB1LG_0LE---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RG_1LE1RB_0RE1LF_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_06 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD1LE_1LA0LE_0LB0RF_1RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_07 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD1LE_1LA0LE_0LB0RF_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18928_08 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LB1RE_1LB1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18928_09 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LB1RE_1LB1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18928_10 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD---_1RE1LF_1LF1RB_0RA0LG_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18928_11 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD---_1RE1LF_1LF1RB_0RA0LG_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18928_12 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD---_1RE1LF_1LF1RB_0RA0LG_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18928_13 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD1LG_1LE1RF_0LF0RB_1RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18928_14 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_0LA0LE_0LC1LE_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;1;0] [0;1] [1;1;0;1;1;0] 15000%N. Qed.
