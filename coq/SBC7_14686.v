(* SBC7_14686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_00 : ~halts (TM_from_str "1RB0RC_1RC0LA_0RD0LF_1RE---_1LC0RA_0LG1RC_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14686_01 : ~halts (TM_from_str "1RB0RC_1RC0LB_0RD1RE_0LE1RF_1LB1RG_0RE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_02 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_---1RF_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_03 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_0RB1RF_1RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_04 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_1RC1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_05 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_1RC1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_06 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1LD_0LA0RE_1RC1RF_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14686_07 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LA1RD_1LE0RE_0RG0LF_0LA---_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101100 d1=101110 d1a=1 *)
Lemma sbc7_14686_08 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RD_1RG1LE_1LD0LF_0RA1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_09 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB1LG_0RE1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB1RG_0RE0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_11 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB1RG_0RE0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB1RG_0RE1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14686_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
