(* SBC7_13388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_00 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RF1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_04 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RF1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA1LE_0RE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13388_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA1RE_0RE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LG_1LE1RF_0LA---_0RG1RE_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_08 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LG_1LE1RF_0LA0RC_0RE1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_09 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LG_1LE1RF_0LA0RC_0RE1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_10 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LG_1LE1RF_0LA0RC_0RE1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LG_1LE1RF_0LA0RC_0RE1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LG_1LE1RF_0LA0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_13 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1RE_1LE1RF_0LA---_0RG0LA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13388_14 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1RE_1LE1RF_0LA---_0RG0LC_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
