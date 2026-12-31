(* SBC7_12384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_12384_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1LC0LE_1RF1RB_0RA0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12384_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1LC0RC_1LA0LG_1LB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_1RC0LC_1RA0RG_1RB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12384_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1LC0RC_1LA0LG_1LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_1RC0LC_1RA0RG_1RD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12384_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RC0LB_1RF1LE_1RA1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12384_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RC0LB_1RF1LE_1RA1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12384_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RC0LB_1RF1LE_1RA1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12384_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RC0LG_1RF1LE_1RA1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12384_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RC0LG_1RF1LE_1RA1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_12384_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RE0LB_1RF1LC_1RA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_12384_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RE0LB_1RF1LC_1RA0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_12384_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RE0LG_1RF1LC_1RA0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_12384_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_0RE0LB_1RF---_1RA0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_12384_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_0RE0LB_1RF---_1RA0LD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_12384_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_0RE0LB_1RF---_1RA0LD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_12384_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_0RE0LB_1RF---_1RA0LD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
