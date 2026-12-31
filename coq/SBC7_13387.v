(* SBC7_13387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_00 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RF_1LE1RA_0LA1RG_0LD---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RF_1LE1RA_0LA1RG_0LD---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RF_1LE1RA_0LA1RG_0LD---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RF_1LE1RA_0LA1RG_0LG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_04 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RG_1LE1RF_0LA0RC_0RE0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RG_1LE1RF_0LA0RC_0RE1RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13387_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1LD_0LA1RF_---0RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0RF1RG_0LA1LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_08 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA---_0RG1RE_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_09 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA---_0RG1RG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_10 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13387_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_13 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA1RG_1RB0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13387_14 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0LC_0RE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
