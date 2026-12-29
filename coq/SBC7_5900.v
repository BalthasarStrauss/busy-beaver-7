(* SBC7_5900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5900_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RD0RD_1RA0LE_1LF1RG_1LD0LF_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LD0LD_1LA0RE_1RF1LG_1RD0RF_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5900_01 : ~halts (TM_from_str "1RB0RE_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5900_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LD_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_5900_03 : ~halts (TM_from_str "1RB0RE_1LC---_1RE1LD_0LB1RF_0RG1RC_0LG0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;0;1;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_5900_04 : ~halts (TM_from_str "1RB0RE_1LC---_1RE1LD_0LB1RF_1LE1RC_0LG0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;0;1;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5900_05 : ~halts (TM_from_str "1RB0RE_1LC---_1RE1LD_0LC0RG_0RF1RC_0LF1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5900_06 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0LE1LB_0RF1RB_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5900_07 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0LE1LB_0RF1RF_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5900_08 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0LE1LF_0RF1RB_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5900_09 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0LE1LF_0RF1RF_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5900_10 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_1LE1LB_0RF0LB_0RG0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5900_11 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_1LE1RG_1LC0LB_1LA0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LF0RD_1RE1LG_1RC0RB_1RA0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5900_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_0RD0LE_0RF1LC_0LB0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5900_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_1RA0LG_1LG0RC_0LC1LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LF1RD_1LA0RG_1RG0LC_0RC1RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_5900_14 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_1RA0LG_1LG0RC_1LF1LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LF1RD_1LA0RG_1RG0LC_1RF1RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
