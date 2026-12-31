(* SBC7_15031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15031_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1LA1RG_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15031_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF0LF_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15031_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF1LF_0RB0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15031_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF1LF_0RB1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15031_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF1LF_0RB1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15031_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF1LG_0RB---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15031_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LF0LD_1RA0LE_0RC0RB_0LG---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15031_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG0LD_0RE0LB_1RA0RE_1LA---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15031_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG0LD_0RE0LB_1RA1LG_1LA---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15031_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG1LA_1LG1RE_1RB0RG_0RB0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15031_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG1LA_1RA1RE_1RB---_0RB1LC_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15031_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LD_1LE1LG_1LB0LF_0LC1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_0LA0RD_1RE1RG_1RB0RF_0RC1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15031_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1LA_0LA1RC_1LA0RG_0LD0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15031_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15031_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
