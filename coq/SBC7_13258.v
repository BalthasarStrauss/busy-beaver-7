(* SBC7_13258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_00 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_1RF1RD_0RC1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_01 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LA_0RF1LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_02 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LA_0RF1RG_0LA0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_03 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LB_0RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_04 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LB_0RF1RG_0LA0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13258_05 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LC_1RF0LA_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13258_06 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LC_1RF0LB_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00011 d1=01011 d1a=01 *)
Lemma sbc7_13258_07 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LC_1RF0LC_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [0;0;1] [1] [0;0;0;1;1] [0;1;0;1;1] [0;0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13258_08 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LC_1RF1LB_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13258_09 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LC_1RF1RD_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13258_10 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LC_1RF1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_11 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LF_0RD0LA_0RG---_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_12 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LG_0RF0LA_1LG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_13 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LG_0RF0LB_1LG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13258_14 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0LG_0RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
