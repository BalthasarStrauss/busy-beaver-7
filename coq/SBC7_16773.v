(* SBC7_16773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16773_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0RE1LB_1RC0RF_0RA1LG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16773_01 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_1RE1LF_1RA1RC_1LC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16773_02 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1RD_0RG0LE_1LG0RC_1LG1RE_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16773_03 : ~halts (TM_from_str "1RB1RC_1LC---_1RG0LD_0RE1LB_1LF1RF_0RA0RF_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16773_04 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA---_0RG0RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_05 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA---_0RG1RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_06 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_07 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_08 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_09 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_10 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_11 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_12 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_13 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16773_14 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RD0LC_1LE1RF_1LA0RG_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
