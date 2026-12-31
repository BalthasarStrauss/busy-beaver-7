(* SBC7_18244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_1RF1RD_0RC0LG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_1RF1RD_0RC0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_1RF1RD_0RC1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_1RF0LA_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_1RF0LB_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_1RF1RD_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1RF1RD_0RC0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1RF1RD_0RC0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1RF1RD_0RC1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1RF1RD_0RC1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_10 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA0LG_0RF1LF_1RC0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18244_11 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1RC1LG_0LF0RF_1LE1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18244_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1RA_0RE0RG_1LF---_0LA0RG_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18244_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1RA_0RE0RG_1LF1LB_0LA---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18244_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1RA_0RE0RG_1LF1RA_0LA---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
