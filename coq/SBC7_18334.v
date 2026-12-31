(* SBC7_18334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18334_00 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD1LE_1LA0LE_0LB0RF_1RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18334_01 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1LC_1LF0RE_1RG0RD_1RD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18334_02 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD1LG_0LE1RB_1RF0LE_1LA0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18334_03 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RC_1RE1RG_0RF1RE_1LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18334_04 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RE_1LA0RB_0LG1RF_1LB---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18334_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LA0LF_1RD1LF_0LB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18334_06 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RD_1RE1RG_0RF1RE_1LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18334_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD0RF_1LE1RB_0LB0RA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18334_08 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF0LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18334_09 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF0LB_0RC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18334_10 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF1RD_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18334_11 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF1RD_0RC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18334_12 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF1RG_0RC1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_18334_13 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LG0LA_0RF0LB_0RC0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18334_14 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RF_0LA0RE_---1LB_1RG1RD_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
